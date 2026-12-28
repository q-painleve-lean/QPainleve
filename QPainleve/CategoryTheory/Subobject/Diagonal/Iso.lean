/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic
public import QPainleve.CategoryTheory.Subobject.MapIso

/-! # The simultaneous quotient under an isomorphism of families -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {M N : C} {I : Type*}
    (e : M ≅ N) {U : I → Subobject M} {V : I → Subobject N}
    (h : ∀ i, mapIsoToOrderIso e (U i) = V i)
    [∀ i, HasCokernel (U i).arrow] [∀ i, HasCokernel (V i).arrow]
    [HasProductsOfShape I C]

/-- An isomorphism carrying the given subobjects onto one another induces
an isomorphism of the two products of quotients. -/
def quotientProductIso :
    (∏ᶜ fun i ↦ cokernel (U i).arrow) ≅ ∏ᶜ fun i ↦ cokernel (V i).arrow :=
  Pi.mapIso fun i ↦ cokernel.mapIso _ _
    (mapIsoToOrderIsoObjIso e (U i) ≪≫ isoOfEq _ _ (h i)) e (by simp)

@[reassoc (attr := simp)]
theorem quotientProductIso_hom_π (i : I) :
    (quotientProductIso e h).hom ≫ Pi.π _ i =
      Pi.π (fun j ↦ cokernel (U j).arrow) i ≫
        cokernel.map _ _ (mapIsoToOrderIsoObjIso e (U i) ≪≫ isoOfEq _ _ (h i)).hom e.hom
          (by simp) := by
  rw [quotientProductIso, Pi.mapIso_hom_π, cokernel.mapIso_hom]

@[reassoc (attr := simp)]
theorem quotientDiagonal_quotientProductIso_hom :
    quotientDiagonal U ≫ (quotientProductIso e h).hom = e.hom ≫ quotientDiagonal V := by
  apply Pi.hom_ext
  intro i
  simp

include h in
/-- Surjectivity of the diagonal depends only on the family up to isomorphism. -/
theorem epi_quotientDiagonal_iff_of_iso :
    Epi (quotientDiagonal U) ↔ Epi (quotientDiagonal V) := by
  rw [← epi_comp_iff_of_isIso (quotientDiagonal U) (quotientProductIso e h).hom,
    quotientDiagonal_quotientProductIso_hom, epi_comp_iff_of_epi]

end CategoryTheory.Subobject
