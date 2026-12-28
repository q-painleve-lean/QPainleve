/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction
public import QPainleve.CategoryTheory.Subobject.Image

/-! # The obstruction computed on intervals under base change -/

public noncomputable section

open CategoryTheory.Limits CategoryTheory.Subobject

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {M : C} {I : Type*} [HasProductsOfShape I C] [HasProductsOfShape I D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]
    [PreservesLimitsOfShape (Discrete I) F]

local notation "img" U:arg =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map F (Subobject.arrow (U i)))

section

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasCoproducts.{w} C] [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D]
    [HasCoproducts.{w'} D]
    {U V : I → Subobject M} (h : U ≤ V) [Epi (quotientDiagonal V)]

local notation "le" =>
  ((fun i ↦ Functor.monotone_imageSubobject_map_arrow F M (h i)) : (img U) ≤ (img V))

/-- The cokernel of the interval computation commutes with base change. Neither
the intersections nor the interval subquotients have to commute individually. -/
def mapIntervalCokernelIso :
    F.obj (cokernel (intervalRestriction h)) ≅ cokernel (intervalRestriction (le)) :=
  letI : Epi (quotientDiagonal (img V)) := (F.epi_map_quotientDiagonal_iff V).mp (by infer_instance)
  F.mapIso (intervalRestrictionCokernelIso h) ≪≫ F.mapDiagonalCokernelIso U ≪≫
    (intervalRestrictionCokernelIso (le)).symm

/-- Compatibility with the canonical comparison to the full cokernel. -/
@[reassoc (attr := simp)]
theorem mapIntervalCokernelIso_hom_comp :
    letI : Epi (quotientDiagonal (img V)) :=
      (F.epi_map_quotientDiagonal_iff V).mp (by infer_instance)
    (F.mapIntervalCokernelIso h).hom ≫ (intervalRestrictionCokernelIso (le)).hom =
      F.map (intervalRestrictionCokernelIso h).hom ≫ (F.mapDiagonalCokernelIso U).hom := by
  simp [mapIntervalCokernelIso]

end

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasCoproducts.{w} C] {U V : I → Subobject M} (h : U ≤ V) [Epi (quotientDiagonal V)]

/-- The cokernel of the pulled differential computes the obstruction to
surjectivity at the requested cut. No monicity is required on either side. -/
def cokernelMapIntervalRestrictionIso :
    cokernel (F.map (intervalRestriction h)) ≅ cokernel (quotientDiagonal (img U)) :=
  (PreservesCokernel.iso F _).symm ≪≫
    F.mapIso (intervalRestrictionCokernelIso h) ≪≫ F.mapDiagonalCokernelIso U

/-- Compatibility with the projection onto the obstruction. -/
@[reassoc (attr := simp)]
theorem π_cokernelMapIntervalRestrictionIso_hom :
    cokernel.π _ ≫ (F.cokernelMapIntervalRestrictionIso h).hom =
      F.map ((intervalProductIso h).hom ≫ kernel.ι (quotientProductProjection h)) ≫
        (F.mapQuotientProductIso U).hom ≫ cokernel.π (quotientDiagonal (img U)) := by
  rw [cokernelMapIntervalRestrictionIso, Iso.trans_hom, Iso.symm_hom,
    ← PreservesCokernel.π_iso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.trans_hom, Functor.mapIso_hom,
    ← Category.assoc, ← Functor.map_comp, π_intervalRestrictionCokernelIso_hom,
    ← Category.assoc (intervalProductIso h).hom, Functor.map_comp, Category.assoc,
    Functor.map_π_mapDiagonalCokernelIso_hom]

end CategoryTheory.Functor
