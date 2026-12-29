/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Locality

/-! # Extension by zero for perfect complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- A complex supported on an open is perfect exactly when its support is
closed in the ambient scheme and its restriction is perfect. -/
theorem isPerfect_iff_of_cohomologySupport_subset {Y : Scheme.{u}}
    [hy : HasDerivedCategory.{w'} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j]
    {K : DerivedCategory X.Modules} (h : cohomologySupport K ⊆ Set.range j) :
    isPerfect X K ↔ IsClosed (cohomologySupport K) ∧ isPerfect Y (j.derivedRestrict.obj K) := by
  refine ⟨fun hk ↦ ⟨isClosed_cohomologySupport hk, isPerfect_derivedRestrict j hk⟩, ?_⟩
  rintro ⟨hc, hk⟩
  apply isPerfect_of_locally_derivedRestrict
  intro x
  by_cases hx : x ∈ cohomologySupport K
  · refine ⟨Y, j, inferInstance, h hx, ?_⟩
    let := HasDerivedCategory.standard Y.Modules
    exact (isPerfect Y).prop_of_iso
      ((@Scheme.Hom.derivedRestrictComp _ _ _ this hy _ (𝟙 Y) j j (Category.id_comp _)).app K)
      (@isPerfect_derivedRestrict _ _ hy this (𝟙 Y) inferInstance _ hk)
  · let V : X.Opens := ⟨_, hc.isOpen_compl⟩
    refine ⟨V, V.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    let := HasDerivedCategory.standard V.toScheme.Modules
    apply (isPerfect V).prop_of_isZero
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, V.range_ι]
    exact disjoint_compl_left

variable (U : X.Opens) [HasDerivedCategory.{w'} U.toScheme.Modules]

/-- Extension by zero preserves perfection precisely for complexes whose
support has closed image in the ambient scheme. -/
@[simp] theorem isPerfect_derivedExtendByZero_iff (K : DerivedCategory U.toScheme.Modules) :
    isPerfect X ((derivedExtendByZero U).obj K) ↔
      isPerfect U K ∧ IsClosed (U.ι '' cohomologySupport K) := by
  have hs := cohomologySupport_derivedExtendByZero_subset U K
  rw [← U.range_ι] at hs
  rw [isPerfect_iff_of_cohomologySupport_subset U.ι hs,
    cohomologySupport_derivedExtendByZero, and_comm]
  exact and_congr_left' ((isPerfect U).prop_iff_of_iso
    (asIso ((derivedExtendByZeroAdjunction U).unit.app K)).symm)

end AlgebraicGeometry.Scheme.Modules
