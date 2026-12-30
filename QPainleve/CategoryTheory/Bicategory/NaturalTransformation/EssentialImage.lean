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
@[simp] theorem toEssImageObjectProperty_comp_ι :
    η.toEssImageObjectProperty ≫ Pseudofunctor.ObjectProperty.ι η.essImageObjectProperty = η := by
  refine StrongTrans.ext (fun i ↦ rfl) fun a ↦ ?_
  apply heq_of_eq
  ext M
  change 𝟙 _ ≫ (η.naturality a).hom.toNatTrans.app M ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    (η.naturality a).hom.toNatTrans.app M
  simp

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
def essImageEquivalence :
    Bicategory.Equivalence F η.essImageObjectProperty.fullsubcategory :=
  η.toEssImageObjectProperty.equivalenceOfIsEquivalence

theorem essImageEquivalence_eq :
    η.essImageEquivalence = η.toEssImageObjectProperty.equivalenceOfIsEquivalence := by rfl

@[simp] theorem essImageEquivalence_hom :
    η.essImageEquivalence.hom = η.toEssImageObjectProperty := by rfl

@[simp] theorem essImageEquivalence_inv_app (i : B) :
    η.essImageEquivalence.inv.app i =
      (η.toEssImageObjectProperty.app i).toFunctor.inv.toCatHom := by rfl

section

variable {P : G.ObjectProperty} [P.IsClosedUnderMapObj] (h : P = η.essImageObjectProperty)

/-- The essential image equivalence with an independently defined target property. -/
def essImageEquivalenceOfEq : Bicategory.Equivalence F P.fullsubcategory := by
  subst P
  exact η.essImageEquivalence

/-- The transported equivalence still uses the componentwise inverse, unit and counit. -/
theorem essImageEquivalenceOfEq_eq :
    let e := η.essImageEquivalenceOfEq h
    letI := e.isEquivalence_hom_app
    e = e.hom.equivalenceOfIsEquivalence := by
  subst P
  change η.essImageEquivalence = _
  rw [essImageEquivalence_eq]
  rfl

@[simp] theorem essImageEquivalenceOfEq_hom_comp_ι :
    (η.essImageEquivalenceOfEq h).hom ≫ P.ι = η := by
  subst P
  exact η.toEssImageObjectProperty_comp_ι

end

/-- The comparison from the reconstructed object to the original object
in the essential image, with the factorization as forward functor. -/
def essImageCounitIso (i : B) :
    (η.essImageEquivalence.inv.app i).toFunctor ⋙
      (η.toEssImageObjectProperty.app i).toFunctor ≅ 𝟭 _ := by
  rw [essImageEquivalence_eq]
  exact (η.toEssImageObjectProperty.app i).toFunctor.asEquivalence.counitIso

@[simp] theorem essImageCounitIso_hom (i : B) :
    (η.essImageCounitIso i).hom =
      eqToHom (by rw [essImageEquivalence_hom, comp_app, Cat.Hom.comp_toFunctor]) ≫
        (η.essImageEquivalence.counit.hom.as.app i).toNatTrans := by
  unfold essImageCounitIso
  generalize_proofs _ _ h₁ _ h₂
  revert h₁ h₂
  rw [essImageEquivalence_eq]
  intro h₁ h₂
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem essImageCounitIso_inv (i : B) :
    (η.essImageCounitIso i).inv =
      (η.essImageEquivalence.counit.inv.as.app i).toNatTrans ≫
        eqToHom (by rw [essImageEquivalence_hom, comp_app, Cat.Hom.comp_toFunctor]) := by
  unfold essImageCounitIso
  generalize_proofs _ _ h₁ _ h₂
  revert h₁ h₂
  rw [essImageEquivalence_eq]
  intro h₁ h₂
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- The pullback comparison of the inverse is compatible with the
original naturality map and with reconstruction in both fibres. -/
@[reassoc] theorem essImageCounitIso_inv_app_naturality {i j : B} (a : i ⟶ j)
    (M : η.essImageObjectProperty.Obj i) :
    (η.essImageCounitIso j).inv.app
        ((η.essImageObjectProperty.fullsubcategory.map a).toFunctor.obj M) ≫
      (η.toEssImageObjectProperty.app j).toFunctor.map
        ((η.essImageEquivalence.inv.naturality a).hom.toNatTrans.app M) =
    (η.essImageObjectProperty.fullsubcategory.map a).toFunctor.map
        ((η.essImageCounitIso i).inv.app M) ≫
      (η.toEssImageObjectProperty.naturality a).inv.toNatTrans.app
        ((η.essImageEquivalence.inv.app i).toFunctor.obj M) := by
  unfold essImageCounitIso
  generalize_proofs _ _ h₁ _ h₂
  revert h₁ h₂
  rw [essImageEquivalence_eq]
  intro h₁ h₂
  have hh₁ : h₁ = rfl := rfl
  have hh₂ : h₂ = rfl := rfl
  rw [hh₁, hh₂]
  let θ := η.toEssImageObjectProperty
  have hc := θ.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp a M
  refine (cancel_mono (θ.naturalityObjIso a ((θ.app i).toFunctor.inv.obj M)).hom).mp ?_
  rw [← naturalityObjIso_inv]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (((η.essImageObjectProperty.fullsubcategory.map a).toFunctor.mapIso
    ((θ.app i).toFunctor.asEquivalence.counitIso.app M)).hom)).mp
  rw [Functor.mapIso_hom, naturalityObjIso_hom]
  erw [Category.assoc, Category.assoc, hc, Iso.inv_hom_id_app, ← Functor.map_comp,
    Iso.inv_hom_id_app, Functor.map_id]
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
