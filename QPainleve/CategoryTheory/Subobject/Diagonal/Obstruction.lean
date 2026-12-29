/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Naturality
public import QPainleve.CategoryTheory.Subobject.Diagonal.BaseChange

/-! # Naturality of the obstruction computed after base change -/

public section

open CategoryTheory.Limits CategoryTheory.Subobject

universe w

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {M : C} {I : Type*} [HasProductsOfShape I C]
    (F : C ⥤ D)
    {U V U' V' : I → Subobject M} (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasCoproducts.{w} C]

variable [F.PreservesZeroMorphisms] [PreservesFiniteColimits F] [HasProductsOfShape I D]
    [PreservesLimitsOfShape (Discrete I) F]

local notation "img" U:arg =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map F (Subobject.arrow (U i)))

local notation "p" =>
  ((fun i ↦ Functor.monotone_imageSubobject_map_arrow F M (u i)) : (img U) ≤ (img U'))

/-- After applying a right exact functor preserving the product, the map on
obstructions still depends only on the requested cuts. In particular neither
auxiliary intersection needs to be preserved by the functor. -/
@[reassoc (attr := simp)]
theorem cokernelMapIntervalRestrictionIso_naturality [Epi (quotientDiagonal V)]
    [Epi (quotientDiagonal V')] :
    cokernel.map _ _ _ _ (F.map_commSq ⟨intervalRestriction_naturality h h' u v⟩).w ≫
        (F.cokernelMapIntervalRestrictionIso h').hom =
      (F.cokernelMapIntervalRestrictionIso h).hom ≫
        cokernel.map (quotientDiagonal (img U)) (quotientDiagonal (img U')) (𝟙 _)
          (quotientProductProjection (p)) (by simp) := by
  rw [← cancel_epi (cokernel.π (F.map (intervalRestriction h)))]
  rw [cokernel.π_desc_assoc, Category.assoc, π_cokernelMapIntervalRestrictionIso_hom,
    π_cokernelMapIntervalRestrictionIso_hom_assoc, cokernel.π_desc,
    ← map_comp_assoc, intervalProductMap_comp_intervalProductIso_hom_ι,
    ← Category.assoc (intervalProductIso h).hom, map_comp, Category.assoc,
    map_quotientProductProjection_assoc]

end CategoryTheory.Functor
