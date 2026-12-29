/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Associator
public import QPainleve.CategoryTheory.Monoidal.Subobject.Image

/-! # Tensor autoequivalences of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [HasImages C]
    {I G : Type*} {A : C} [MonObj A]

local notation "F" => Mod.Labelled I G A
local notation "R" => MonoidalCategory.tensorRight

variable {L K : C}

section

variable [(R K).PreservesImageSubobjects] (e : L ⊗ K ≅ 𝟙_ C)

/-- Cancel successive twists using the specified identification of their
product with the unit object. -/
def tensorByCancelIso : tensorBy (I := I) (G := G) (A := A) L ⋙ tensorBy K ≅ 𝟭 F :=
  (tensorByAssocIso L K).symm ≪≫ tensorByIso e ≪≫ tensorByUnitIso

@[simp] theorem tensorByCancelIso_hom_app_iso (M : F) :
    ((tensorByCancelIso e).hom.app M).iso =
      (M.W.tensorLeftAssocIso L K).symm ≪≫ M.W.tensorLeft.mapIso e ≪≫ M.W.tensorLeftUnitIso := by
  simp only [tensorByCancelIso, Iso.trans_hom, NatTrans.comp_app, comp_iso, Iso.symm_hom,
    tensorByAssocIso_inv_app_iso, tensorByIso_hom_app_iso, tensorByUnitIso_hom_app_iso]
  rfl

@[simp] theorem tensorByCancelIso_inv_app_iso (M : F) :
    ((tensorByCancelIso e).inv.app M).iso =
      (M.W.tensorLeftUnitIso.symm ≪≫ M.W.tensorLeft.mapIso e.symm) ≪≫
        M.W.tensorLeftAssocIso L K := by
  simp only [tensorByCancelIso, Iso.trans_inv, NatTrans.comp_app, comp_iso, Iso.symm_inv,
    tensorByAssocIso_hom_app_iso, tensorByIso_inv_app_iso, tensorByUnitIso_inv_app_iso]
  rfl

end

variable (e : L ⊗ K ≅ 𝟙_ C) (d : K ⊗ L ≅ 𝟙_ C)

/-- Tensoring by an invertible object is an equivalence on labelled
modules with inverse given by the chosen inverse tensor factor. -/
def tensorByEquivalence : F ≌ F := by
  have := Functor.preservesImageSubobjects_tensorRight_of_iso e d
  have := Functor.preservesImageSubobjects_tensorRight_of_iso d e
  exact Equivalence.mk (tensorBy L) (tensorBy K) (tensorByCancelIso e).symm (tensorByCancelIso d)

@[simp] theorem tensorByEquivalence_functor :
    (tensorByEquivalence (A := A) (I := I) (G := G) e d).functor = tensorBy L := by rfl

@[simp] theorem tensorByEquivalence_inverse :
    (tensorByEquivalence (A := A) (I := I) (G := G) e d).inverse = tensorBy K := by rfl

@[simp] theorem tensorByEquivalence_counitIso_hom_app (M : F) :
    (tensorByEquivalence e d).counitIso.hom.app M =
      letI := Functor.preservesImageSubobjects_tensorRight_of_iso e d
      eqToHom (by rw [tensorByEquivalence_inverse, tensorByEquivalence_functor]) ≫
        (tensorByCancelIso (A := A) (I := I) (G := G) d).hom.app M := by
  simp only [tensorByEquivalence, Equivalence.mk]
  erw [eqToHom_refl, Category.id_comp]

@[simp] theorem tensorByEquivalence_counitIso_inv_app (M : F) :
    (tensorByEquivalence e d).counitIso.inv.app M =
      letI := Functor.preservesImageSubobjects_tensorRight_of_iso e d
      (tensorByCancelIso (A := A) (I := I) (G := G) d).inv.app M ≫
        eqToHom (by rw [tensorByEquivalence_inverse, tensorByEquivalence_functor]) := by
  simp only [tensorByEquivalence, Equivalence.mk]
  erw [eqToHom_refl, Category.comp_id]

@[simp] theorem tensorByEquivalence_unitIso_hom_app (M : F) :
    (tensorByEquivalence e d).unitIso.hom.app M =
      letI := Functor.preservesImageSubobjects_tensorRight_of_iso e d
      letI := Functor.preservesImageSubobjects_tensorRight_of_iso d e
      (Equivalence.adjointifyη (tensorByCancelIso (A := A) (I := I) (G := G) e).symm
        (tensorByCancelIso d)).hom.app M ≫
          eqToHom (by rw [tensorByEquivalence_inverse, tensorByEquivalence_functor]) := by
  simp only [tensorByEquivalence, Equivalence.mk]
  erw [eqToHom_refl, Category.comp_id]

@[simp] theorem tensorByEquivalence_unitIso_inv_app (M : F) :
    (tensorByEquivalence e d).unitIso.inv.app M =
      letI := Functor.preservesImageSubobjects_tensorRight_of_iso e d
      letI := Functor.preservesImageSubobjects_tensorRight_of_iso d e
      eqToHom (by rw [tensorByEquivalence_inverse, tensorByEquivalence_functor]) ≫
        (Equivalence.adjointifyη (tensorByCancelIso (A := A) (I := I) (G := G) e).symm
          (tensorByCancelIso d)).inv.app M := by
  simp only [tensorByEquivalence, Equivalence.mk]
  erw [eqToHom_refl, Category.id_comp]

end CategoryTheory.Mod.Labelled
