/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Quotient.Basic

/-! # The simultaneous quotient map and its comparison under a functor

A family of subobjects gives a map into the product of the quotients.
The comparison uses images in the new ambient object, so it requires
no preservation of monomorphisms.
-/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    {M : C} {I : Type*}

namespace Subobject

variable (U : I → Subobject M) [∀ i, HasCokernel (U i).arrow]
    [HasProduct fun i ↦ cokernel (U i).arrow]

/-- The diagonal to all quotients by the specified subobjects. -/
def quotientDiagonal : M ⟶ ∏ᶜ fun i ↦ cokernel (U i).arrow :=
  Pi.lift fun i ↦ cokernel.π (U i).arrow

@[reassoc (attr := simp)]
theorem quotientDiagonal_π (i : I) :
    quotientDiagonal U ≫ Pi.π _ i = cokernel.π (U i).arrow :=
  Pi.lift_comp_π _ _

theorem quotientDiagonal_def :
    quotientDiagonal U = Pi.lift (fun i ↦ cokernel.π (U i).arrow) := by rfl

end Subobject

namespace Functor

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

variable [HasCokernels C] [HasCokernels D] [HasImages D] [HasProductsOfShape I D]
    (U : I → Subobject M) [HasProduct fun i ↦ cokernel (U i).arrow]
    [∀ i, Epi (factorThruImage (F.map (U i).arrow))]
    [∀ i, PreservesColimit (parallelPair (U i).arrow 0) F]
    [PreservesLimit (Discrete.functor fun i ↦ cokernel (U i).arrow) F]

local notation "V" => fun i ↦ imageSubobject (F.map (Subobject.arrow (U i)))

/-- Comparison on simultaneous quotients for a functor preserving the respective
cokernels and their product. -/
def mapQuotientProductIso :
    F.obj (∏ᶜ fun i ↦ cokernel (U i).arrow) ≅ ∏ᶜ fun i ↦ cokernel ((V) i).arrow :=
  PreservesProduct.iso F _ ≪≫ Pi.mapIso (fun i ↦ F.mapCokernelArrowIso (U i))

@[reassoc (attr := simp)]
theorem mapQuotientProductIso_hom_π (i : I) :
    (F.mapQuotientProductIso U).hom ≫ Pi.π _ i =
      F.map (Pi.π (fun j ↦ cokernel (U j).arrow) i) ≫ (F.mapCokernelArrowIso (U i)).hom := by
  rw [mapQuotientProductIso, Iso.trans_hom, Category.assoc, PreservesProduct.iso_hom]
  change piComparison F _ ≫ Limits.Pi.map (fun j ↦ (F.mapCokernelArrowIso (U j)).hom) ≫ _ = _
  rw [Pi.map_π, ← Category.assoc, piComparison_comp_π]

@[reassoc (attr := simp)]
theorem map_quotientDiagonal :
    F.map (Subobject.quotientDiagonal U) ≫ (F.mapQuotientProductIso U).hom =
      Subobject.quotientDiagonal (V) := by
  ext i
  rw [Category.assoc, mapQuotientProductIso_hom_π, ← Category.assoc, ← F.map_comp,
    Subobject.quotientDiagonal_π, map_π_mapCokernelArrowIso_hom, Subobject.quotientDiagonal_π]

/-- The comparison tests epimorphy on the recomputed diagonal. -/
theorem epi_map_quotientDiagonal_iff :
    Epi (F.map (Subobject.quotientDiagonal U)) ↔ Epi (Subobject.quotientDiagonal (V)) := by
  rw [← F.map_quotientDiagonal U, epi_comp_iff_of_isIso]

section

open CategoryTheory.Subobject

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {M : C} {I : Type*} [HasProductsOfShape I C] [HasProductsOfShape I D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteColimits F]
    [PreservesLimitsOfShape (Discrete I) F]

local notation "img" U:arg =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map F (Subobject.arrow (U i)))

/-- The cokernel always commutes with right exact base change preserving the product. -/
def mapDiagonalCokernelIso (U : I → Subobject M) :
    F.obj (cokernel (quotientDiagonal U)) ≅ cokernel (quotientDiagonal (img U)) :=
  PreservesCokernel.iso F _ ≪≫ cokernel.mapIso _ _ (Iso.refl _) (F.mapQuotientProductIso U)
    (by rw [map_quotientDiagonal, Iso.refl_hom, Category.id_comp])

@[reassoc (attr := simp)]
theorem map_π_mapDiagonalCokernelIso_hom (U : I → Subobject M) :
    F.map (cokernel.π (quotientDiagonal U)) ≫ (F.mapDiagonalCokernelIso U).hom =
      (F.mapQuotientProductIso U).hom ≫ cokernel.π (quotientDiagonal (img U)) := by
  simp [mapDiagonalCokernelIso, cokernel.mapIso]

end

end Functor

end CategoryTheory
