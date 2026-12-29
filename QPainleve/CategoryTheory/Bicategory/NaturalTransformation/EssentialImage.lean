/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty

/-! # Equivalence onto the fibrewise essential image -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G)

/-- Factor a strong transformation through its fibrewise essential image.
Tau Ceti's `toEssImage` targets a discrete presheaf. This factorization
retains every morphism in the full subcategory of each target fibre. -/
@[expose] def toEssImageObjectProperty : F ⟶ η.essImageObjectProperty.fullsubcategory :=
  η.essImageObjectProperty.lift η (fun i x ↦ by
    rw [essImageObjectProperty_prop]
    exact (η.app i).toFunctor.obj_mem_essImage x)

/-- The factorization followed by the inclusion is strictly the original
transformation, including its naturality isomorphisms. -/
theorem toEssImageObjectProperty_comp_ι :
    η.toEssImageObjectProperty ≫ Pseudofunctor.ObjectProperty.ι η.essImageObjectProperty = η := by
  refine StrongTrans.ext (fun i ↦ rfl) fun a ↦ ?_
  apply heq_of_eq
  ext M
  change 𝟙 _ ≫ (η.naturality a).hom.toNatTrans.app M ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    (η.naturality a).hom.toNatTrans.app M
  simp

/-- The canonical comparison of the essential-image factorization with
the given strong transformation, with identity components on both sides. -/
def toEssImageObjectPropertyCompιIso :
    η.toEssImageObjectProperty ≫ Pseudofunctor.ObjectProperty.ι η.essImageObjectProperty ≅ η :=
  eqToIso η.toEssImageObjectProperty_comp_ι

@[simp] theorem toEssImageObjectPropertyCompιIso_hom_app_app (i : B) (M : F.obj i) :
    (η.toEssImageObjectPropertyCompιIso.hom.as.app i).toNatTrans.app M =
      𝟙 ((η.app i).toFunctor.obj M) := by
  rw [toEssImageObjectPropertyCompιIso, eqToIso.hom, StrongTrans.eqToHom_as_app]
  erw [eqToHom_refl]
  rfl

@[simp] theorem toEssImageObjectPropertyCompιIso_inv_app_app (i : B) (M : F.obj i) :
    (η.toEssImageObjectPropertyCompιIso.inv.as.app i).toNatTrans.app M =
      𝟙 ((η.app i).toFunctor.obj M) := by
  rw [toEssImageObjectPropertyCompιIso, eqToIso.inv, StrongTrans.eqToHom_as_app]
  erw [eqToHom_refl]
  rfl

@[simp] theorem toEssImageObjectProperty_app_obj_obj (i : B) (M : F.obj i) :
    ((η.toEssImageObjectProperty.app i).toFunctor.obj M).obj = (η.app i).toFunctor.obj M := by rfl

@[simp] theorem toEssImageObjectProperty_app_map_hom (i : B)
    {M N : F.obj i} (φ : M ⟶ N) :
    ((η.toEssImageObjectProperty.app i).toFunctor.map φ).hom = (η.app i).toFunctor.map φ := by rfl

@[simp] theorem toEssImageObjectProperty_naturality_hom_app_hom {i j : B}
    (a : i ⟶ j) (M : F.obj i) :
    ((η.toEssImageObjectProperty.naturality a).hom.toNatTrans.app M).hom =
      (η.naturality a).hom.toNatTrans.app M := by rfl

@[simp] theorem toEssImageObjectProperty_naturality_inv_app_hom {i j : B}
    (a : i ⟶ j) (M : F.obj i) :
    ((η.toEssImageObjectProperty.naturality a).inv.toNatTrans.app M).hom =
      (η.naturality a).inv.toNatTrans.app M := by rfl

instance isEquivalence_toEssImageObjectProperty_app (i : B)
    [(η.app i).toFunctor.Full] [(η.app i).toFunctor.Faithful] :
    (η.toEssImageObjectProperty.app i).toFunctor.IsEquivalence := by
  suffices ∀ h, ((η.essImageObjectProperty.prop i).lift (η.app i).toFunctor h).IsEquivalence from
    this (fun M ↦ ((η.toEssImageObjectProperty.app i).toFunctor.obj M).property)
  rw [η.essImageObjectProperty_prop i]
  exact fun _ ↦ CategoryTheory.Equivalence.fullyFaithfulToEssImage (η.app i).toFunctor

variable [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.Faithful]

/-- Fibrewise full faithfulness gives an equivalence with the essential
image, including all pullback comparisons for the inverse. -/
@[expose] def essImageEquivalence :
    Bicategory.Equivalence F η.essImageObjectProperty.fullsubcategory :=
  η.toEssImageObjectProperty.equivalenceOfIsEquivalence

@[simp] theorem essImageEquivalence_hom :
    η.essImageEquivalence.hom = η.toEssImageObjectProperty := by rfl

@[simp] theorem essImageEquivalence_inv_app (i : B) :
    η.essImageEquivalence.inv.app i =
      (η.toEssImageObjectProperty.app i).toFunctor.inv.toCatHom := by rfl

end CategoryTheory.Pseudofunctor.StrongTrans
