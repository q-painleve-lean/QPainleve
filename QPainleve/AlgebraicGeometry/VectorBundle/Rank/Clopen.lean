/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Stratum

/-! # The constant rank stratum of a vector bundle -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E.obj, U))

/-- For a bundle it suffices to check the rank at the points in
the image of the test scheme. -/
theorem isVectorBundleOfRank_pullback_iff_range_subset (g : Y ⟶ X) (r : ℕ) :
    isVectorBundleOfRank Y r ((Scheme.Modules.pullback g).obj E.obj) ↔
      Set.range g ⊆ E.rankLocus r := by
  rw [isVectorBundleOfRank_iff, Set.range_subset_iff]
  constructor
  · rintro ⟨hl, hr⟩ y
    apply mem_rankLocus.mpr
    rw [← rank_mk_pullback_obj_apply g E hl]
    exact (isConstantRank_iff _ r).mp hr y
  intro h
  refine ⟨isFiniteLocallyFree_pullback g E.property, (isConstantRank_iff _ r).mpr fun y ↦ ?_⟩
  rw [rank_mk_pullback_obj_apply]
  exact mem_rankLocus.mp (h y)

/-- For a finite locally free sheaf the locally closed stratum is
the usual clopen rank locus, as a subobject of the base. -/
theorem rankStratum_eq_rankLocus (r : ℕ) :
    E.obj.rankStratum hE r = Subobject.mk (Scheme.Opens.ι (X := X) (E.rankLocus r).toOpens) := by
  let V : X.Opens := (E.rankLocus r).toOpens
  let D := E.obj.rankStratum hE r
  apply le_antisymm
  · have hr : Set.range D.arrow ⊆ Set.range V.ι := by
      rw [V.range_ι]
      exact (E.isVectorBundleOfRank_pullback_iff_range_subset _ _).mp
        (E.obj.isVectorBundleOfRank_rankStratum hE r)
    exact Subobject.le_mk_of_comm (IsOpenImmersion.lift V.ι D.arrow hr)
      (IsOpenImmersion.lift_fac _ _ _)
  · apply Subobject.mk_le_of_comm (D.factorThru V.ι ?_) (D.factorThru_arrow _ _)
    rw [show D = E.obj.rankStratum hE r from rfl, rankStratum_factors_iff,
      E.isVectorBundleOfRank_pullback_iff_range_subset, V.range_ι]
    exact Set.Subset.rfl

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
