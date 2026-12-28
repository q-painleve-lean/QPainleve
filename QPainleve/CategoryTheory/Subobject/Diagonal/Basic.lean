/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Subobject.Limits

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

section Single

variable (U : Subobject M) [HasCokernel U.arrow] [PreservesColimit (parallelPair U.arrow 0) F]
    [HasImage (F.map U.arrow)] [Epi (factorThruImage (F.map U.arrow))]
    [HasCokernel (F.map U.arrow)] [HasCokernel (image.ι (F.map U.arrow))]
    [HasCokernel (imageSubobject (F.map U.arrow)).arrow]

/-- Applying the functor to a quotient gives the quotient by the image of the
mapped subobject inclusion. -/
def mapQuotientIso :
    F.obj (cokernel U.arrow) ≅ cokernel (imageSubobject (F.map U.arrow)).arrow :=
  PreservesCokernel.iso F U.arrow ≪≫ (cokernelImageι (F.map U.arrow)).symm ≪≫
    cokernel.mapIso _ _ (imageSubobjectIso (F.map U.arrow)).symm (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, imageSubobject_arrow'])

@[reassoc (attr := simp)]
theorem map_π_mapQuotientIso_hom :
    F.map (cokernel.π U.arrow) ≫ (F.mapQuotientIso U).hom =
      cokernel.π (imageSubobject (F.map U.arrow)).arrow := by
  simp [mapQuotientIso, cokernel.mapIso]

end Single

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
  PreservesProduct.iso F _ ≪≫ Pi.mapIso (fun i ↦ F.mapQuotientIso (U i))

@[reassoc (attr := simp)]
theorem mapQuotientProductIso_hom_π (i : I) :
    (F.mapQuotientProductIso U).hom ≫ Pi.π _ i =
      F.map (Pi.π (fun j ↦ cokernel (U j).arrow) i) ≫ (F.mapQuotientIso (U i)).hom := by
  rw [mapQuotientProductIso, Iso.trans_hom, Category.assoc, PreservesProduct.iso_hom]
  change piComparison F _ ≫ Limits.Pi.map (fun j ↦ (F.mapQuotientIso (U j)).hom) ≫ _ = _
  rw [Pi.map_π, ← Category.assoc, piComparison_comp_π]

@[reassoc (attr := simp)]
theorem map_quotientDiagonal :
    F.map (Subobject.quotientDiagonal U) ≫ (F.mapQuotientProductIso U).hom =
      Subobject.quotientDiagonal (V) := by
  ext i
  rw [Category.assoc, mapQuotientProductIso_hom_π, ← Category.assoc, ← F.map_comp,
    Subobject.quotientDiagonal_π, map_π_mapQuotientIso_hom, Subobject.quotientDiagonal_π]

/-- The comparison tests epimorphy on the recomputed diagonal. -/
theorem epi_map_quotientDiagonal_iff :
    Epi (F.map (Subobject.quotientDiagonal U)) ↔ Epi (Subobject.quotientDiagonal (V)) := by
  rw [← F.map_quotientDiagonal U, epi_comp_iff_of_isIso]

end Functor

end CategoryTheory
