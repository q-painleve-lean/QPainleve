/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Associator
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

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

variable [HasEqualizers C] [Balanced C] {L K : C}

section

variable [(R K).PreservesEpimorphisms] (e : L ⊗ K ≅ 𝟙_ C)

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

end

variable (e : L ⊗ K ≅ 𝟙_ C) (d : K ⊗ L ≅ 𝟙_ C)

/-- Tensoring by an invertible object is an equivalence on labelled
modules with inverse given by the chosen inverse tensor factor. -/
@[expose] def tensorByEquivalence : F ≌ F := by
  have : (R L).IsEquivalence := by
    rw [← tensorRightEquivalenceOfIso_functor e d]
    infer_instance
  have : (R K).IsEquivalence := by
    rw [← tensorRightEquivalenceOfIso_inverse e d]
    infer_instance
  exact Equivalence.mk (tensorBy L) (tensorBy K) (tensorByCancelIso e).symm (tensorByCancelIso d)

@[simp] theorem tensorByEquivalence_functor :
    (tensorByEquivalence (A := A) (I := I) (G := G) e d).functor = tensorBy L := by rfl

@[simp] theorem tensorByEquivalence_inverse :
    (tensorByEquivalence (A := A) (I := I) (G := G) e d).inverse = tensorBy K := by rfl

end CategoryTheory.Mod.Labelled
