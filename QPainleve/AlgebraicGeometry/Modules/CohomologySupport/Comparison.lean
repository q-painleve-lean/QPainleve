/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Containment
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Restriction

/-!
# Comparing families of complexes over affine charts

An open of the base over which the source support stays inside a chart
allows restriction of all maps from that source to the chart. When both
supports stay inside the chart one can recover isomorphisms uniquely.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules}

variable {S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {U : X.Opens}
    (hUV : U ≤ f ⁻¹ᵁ V) [HasDerivedCategory.{w'} (f ⁻¹ᵁ V).toScheme.Modules]

/-- Test the comparison locus by support after restricting to the chosen base open. -/
theorem subset_cohomologySupportInside_iff_restrict :
    (V : Set S) ⊆ cohomologySupportInside f K U ↔
      cohomologySupport ((f ⁻¹ᵁ V).ι.derivedRestrict.obj K) ⊆ Set.range (X.homOfLE hUV) := by
  rw [subset_cohomologySupportInside_iff, cohomologySupport_derivedRestrict,
    ← Set.image_subset_image_iff (f := (f ⁻¹ᵁ V).ι) (f ⁻¹ᵁ V).ι.isOpenEmbedding.injective,
    Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Hom.coe_preimage, Set.inter_comm,
    ← Set.range_comp]
  have he : (⇑(f ⁻¹ᵁ V).ι) ∘ (⇑(X.homOfLE hUV)) = U.ι :=
    congrArg (fun g : U.toScheme ⟶ X ↦ ⇑g) (X.homOfLE_ι hUV)
  rw [he, U.range_ι]

variable [HasDerivedCategory.{w''} U.toScheme.Modules]

/-- Arbitrary targets on the family over `V` are allowed. -/
theorem derivedRestrict_map_bijective_of_subset_cohomologySupportInside
    (hs : (V : Set S) ⊆ cohomologySupportInside f K U)
    (N : DerivedCategory (f ⁻¹ᵁ V).toScheme.Modules) :
    Function.Bijective ((X.homOfLE hUV).derivedRestrict.map :
      ((f ⁻¹ᵁ V).ι.derivedRestrict.obj K ⟶ N) → _) :=
  derivedRestrict_map_bijective_of_cohomologySupport_subset _
    ((subset_cohomologySupportInside_iff_restrict f hUV).mp hs) N

/-- An isomorphism on the chart extends uniquely over the base open. Its
restriction is compared to the given one by the composition constraints. -/
theorem existsUnique_iso_of_subset_cohomologySupportInside
    (hK : (V : Set S) ⊆ cohomologySupportInside f K U)
    (hL : (V : Set S) ⊆ cohomologySupportInside f L U)
    (e : U.ι.derivedRestrict.obj K ≅ U.ι.derivedRestrict.obj L) :
    let a := Hom.derivedRestrictComp (X.homOfLE hUV) _ _ (X.homOfLE_ι hUV)
    ∃! b : (f ⁻¹ᵁ V).ι.derivedRestrict.obj K ≅ (f ⁻¹ᵁ V).ι.derivedRestrict.obj L,
      (X.homOfLE hUV).derivedRestrict.mapIso b = a.app K ≪≫ e ≪≫ (a.app L).symm := by
  intro a
  exact existsUnique_iso_of_cohomologySupport_subset _
    ((subset_cohomologySupportInside_iff_restrict f hUV).mp hK)
    ((subset_cohomologySupportInside_iff_restrict f hUV).mp hL) _

end AlgebraicGeometry.Scheme.Modules
