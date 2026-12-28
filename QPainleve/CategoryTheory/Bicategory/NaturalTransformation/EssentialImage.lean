/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! # Equivalence onto the fibrewise essential image -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G)

/-- Factor a strong transformation through its fibrewise essential image. -/
@[expose] def toEssImage : F ⟶ η.essImageObjectProperty.fullsubcategory :=
  η.essImageObjectProperty.lift η (fun i x ↦ by
    rw [essImageObjectProperty_prop]
    exact (η.app i).toFunctor.obj_mem_essImage x)

@[simp] theorem toEssImage_app_obj_obj (i : B) (M : F.obj i) :
    ((η.toEssImage.app i).toFunctor.obj M).obj = (η.app i).toFunctor.obj M := by rfl

@[simp] theorem toEssImage_app_map_hom (i : B) {M N : F.obj i} (φ : M ⟶ N) :
    ((η.toEssImage.app i).toFunctor.map φ).hom = (η.app i).toFunctor.map φ := by rfl

@[simp] theorem toEssImage_naturality_hom_app_hom {i j : B} (a : i ⟶ j) (M : F.obj i) :
    ((η.toEssImage.naturality a).hom.toNatTrans.app M).hom =
      (η.naturality a).hom.toNatTrans.app M := by rfl

@[simp] theorem toEssImage_naturality_inv_app_hom {i j : B} (a : i ⟶ j) (M : F.obj i) :
    ((η.toEssImage.naturality a).inv.toNatTrans.app M).hom =
      (η.naturality a).inv.toNatTrans.app M := by rfl

instance isEquivalence_toEssImage_app (i : B)
    [(η.app i).toFunctor.Full] [(η.app i).toFunctor.Faithful] :
    (η.toEssImage.app i).toFunctor.IsEquivalence := by
  unfold toEssImage
  apply (CategoryTheory.ObjectProperty.isEquivalence_lift_iff
    (η.essImageObjectProperty.prop i) (η.app i).toFunctor _).mpr
  rw [essImageObjectProperty_prop, CategoryTheory.ObjectProperty.isoClosure_eq_self]

variable [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.Faithful]

/-- Fibrewise full faithfulness gives an equivalence with the essential
image, including all pullback comparisons for the inverse. -/
@[expose] def essImageEquivalence :
    Bicategory.Equivalence F η.essImageObjectProperty.fullsubcategory :=
  η.toEssImage.equivalenceOfIsEquivalence

@[simp] theorem essImageEquivalence_hom :
    η.essImageEquivalence.hom = η.toEssImage := by rfl

@[simp] theorem essImageEquivalence_inv_app (i : B) :
    η.essImageEquivalence.inv.app i = (η.toEssImage.app i).toFunctor.inv.toCatHom := by rfl

end CategoryTheory.Pseudofunctor.StrongTrans
