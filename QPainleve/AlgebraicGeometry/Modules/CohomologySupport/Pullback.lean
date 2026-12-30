/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.ResidueRank

/-! # Cohomological support under arbitrary derived pullback -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti TauCeti.DerivedDeRham

universe u v w

open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules} (f : Y ⟶ X)

/-- The support cannot increase under derived pullback, even for an unbounded
complex of arbitrary module sheaves. -/
theorem cohomologySupport_derivedPullback_subset (K : DerivedCategory X.Modules) :
    cohomologySupport (f.derivedPullback.obj K) ⊆ f ⁻¹' cohomologySupport K := by
  intro y
  contrapose
  intro h
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk (f y)))
  let := HasDerivedCategory.standard (ModuleCat.{u} (Y.presheaf.stalk y))
  rw [notMem_cohomologySupport_iff]
  exact IsZero.of_iso ((derivedExtendScalars (f.stalkMap y).hom).map_isZero
    ((notMem_cohomologySupport_iff K (f y)).mp h)) ((f.derivedPullbackCompLinearStalkIso y).app K)

/-- The same containment holds for the closed supports. -/
theorem closure_cohomologySupport_derivedPullback_subset (K : DerivedCategory X.Modules) :
    closure (cohomologySupport (f.derivedPullback.obj K)) ⊆ f ⁻¹' closure (cohomologySupport K) :=
  closure_minimal ((f.cohomologySupport_derivedPullback_subset K).trans
    (Set.preimage_mono subset_closure)) (isClosed_closure.preimage f.continuous)

/-- The converse at a point only requires perfection of the original stalk there. -/
theorem mem_cohomologySupport_derivedPullback_iff_of_isPerfect_stalk (y : Y)
    (h : letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk (f y)))
         IsPerfect (X.presheaf.stalk (f y)) ((linearStalkFunctor (f y)).mapDerivedCategory.obj K)) :
    y ∈ cohomologySupport (f.derivedPullback.obj K) ↔ f y ∈ cohomologySupport K := by
  refine ⟨fun hy ↦ f.cohomologySupport_derivedPullback_subset K hy, ?_⟩
  contrapose
  intro hy
  rw [notMem_cohomologySupport_iff_residueHomologyRank_eq_zero_of_isPerfect_stalk h]
  intro i
  rw [← residueHomologyRank_derivedPullback f y i]
  exact residueHomologyRank_eq_zero_of_notMem_cohomologySupport hy i

/-- The support of a perfect complex commutes with arbitrary derived pullback. -/
@[simp] theorem cohomologySupport_derivedPullback (hK : isPerfect X K) :
    cohomologySupport (f.derivedPullback.obj K) = f ⁻¹' cohomologySupport K := by
  ext y
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk (f y)))
  exact f.mem_cohomologySupport_derivedPullback_iff_of_isPerfect_stalk y
    (isPerfect_linearStalkFunctor_obj (f y) hK)

end AlgebraicGeometry.Scheme.Hom
