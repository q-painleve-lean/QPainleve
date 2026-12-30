/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty

/-! # Inclusions of full subpseudofunctors -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {B : Type*} [Bicategory B] {F : B ⥤ᵖ Cat.{v, u}}
    {P Q : F.ObjectProperty}

@[ext] theorem ext (e : ∀ i M, P.prop i M ↔ Q.prop i M) : P = Q := by
  cases P
  cases Q
  congr
  exact funext fun i ↦ funext fun M ↦ propext (e i M)

variable [P.IsClosedUnderMapObj] [Q.IsClosedUnderMapObj]

section Inclusion

variable (h : ∀ i, P.prop i ≤ Q.prop i)

/-- The inclusion induced by a fibrewise implication of properties. -/
def ιOfLE : P.fullsubcategory ⟶ Q.fullsubcategory :=
  Q.lift P.ι (fun i M ↦ h i _ M.property)

/-- Each component is the ordinary full subcategory inclusion. -/
theorem ιOfLE_app_toFunctor (i : B) :
    ((ιOfLE h).app i).toFunctor = CategoryTheory.ObjectProperty.ιOfLE (h i) := (rfl)

@[simp] theorem ιOfLE_app_obj {i : B} (M : P.Obj i) :
    (((ιOfLE h).app i).toFunctor.obj M).obj = M.obj := (rfl)

@[simp] theorem ιOfLE_app_map {i : B} {M N : P.Obj i} (a : M ⟶ N) :
    (((ιOfLE h).app i).toFunctor.map a).hom =
      eqToHom (ιOfLE_app_obj h M) ≫ a.hom ≫ eqToHom (ιOfLE_app_obj h N).symm := by
  change a.hom = 𝟙 _ ≫ a.hom ≫ 𝟙 _
  simp

/-- Inclusion commutes strictly with reindexing. -/
theorem ιOfLE_map_obj {i j : B} (f : i ⟶ j) (M : P.Obj i) :
    ((ιOfLE h).app j).toFunctor.obj ((P.map f).obj M) =
      (Q.map f).obj (((ιOfLE h).app i).toFunctor.obj M) := by
  rw [ιOfLE_app_toFunctor, ιOfLE_app_toFunctor]
  rfl

@[simp] theorem ιOfLE_naturality_hom_app {i j : B} (f : i ⟶ j) (M : P.Obj i) :
    ((ιOfLE h).naturality f).hom.toNatTrans.app M = eqToHom (ιOfLE_map_obj h f M) := (rfl)

@[simp] theorem ιOfLE_naturality_inv_app {i j : B} (f : i ⟶ j) (M : P.Obj i) :
    ((ιOfLE h).naturality f).inv.toNatTrans.app M = eqToHom (ιOfLE_map_obj h f M).symm := (rfl)

/-- The inclusion is fully faithful in every fibre. -/
def fullyFaithfulιOfLE (i : B) : ((ιOfLE h).app i).toFunctor.FullyFaithful := by
  rw [ιOfLE_app_toFunctor]
  exact CategoryTheory.ObjectProperty.fullyFaithfulιOfLE (h i)

/-- For an isomorphism-closed source the essential image is the source property. -/
theorem ιOfLE_essImage_iff (i : B) [(P.prop i).IsClosedUnderIsomorphisms] (M : Q.Obj i) :
    (ιOfLE h).essImageObjectProperty.prop i M ↔ P.prop i M.obj := by
  rw [StrongTrans.essImageObjectProperty_prop, ιOfLE_app_toFunctor]
  change ((Q.prop i).lift (P.prop i).ι (fun N ↦ h i _ N.property)).essImage M ↔ _
  erw [CategoryTheory.ObjectProperty.essImage_lift, CategoryTheory.ObjectProperty.essImage_ι,
    CategoryTheory.ObjectProperty.isoClosure_eq_self,
    CategoryTheory.ObjectProperty.prop_inverseImage_iff]
  rfl

@[simp] theorem ιOfLE_refl (h : ∀ i, P.prop i ≤ P.prop i) :
    ιOfLE h = 𝟙 P.fullsubcategory := by
  refine StrongTrans.ext (fun _ ↦ rfl) ?_
  intro i j a
  apply heq_of_eq
  ext M
  exact (Category.id_comp (𝟙 ((P.map a).obj M))).symm

/-- Composing inclusions amounts to composing their fibrewise implications. -/
@[simp] theorem ιOfLE_comp {R : F.ObjectProperty} [R.IsClosedUnderMapObj]
    (k : ∀ i, Q.prop i ≤ R.prop i) :
    ιOfLE h ≫ ιOfLE k = ιOfLE (fun i ↦ (h i).trans (k i)) := by
  refine StrongTrans.ext (fun _ ↦ rfl) ?_
  intro i j a
  apply heq_of_eq
  ext M
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
    𝟙 ((R.map a).obj (((ιOfLE k).app i).toFunctor.obj (((ιOfLE h).app i).toFunctor.obj M)))
  simp

end Inclusion

/-- Identifying two pullback-stable conditions does not change the underlying
objects, arrows, or pullback comparisons of the corresponding families. -/
def equivalenceOfIff (e : ∀ i M, P.prop i M ↔ Q.prop i M) :
    Bicategory.Equivalence P.fullsubcategory Q.fullsubcategory := by
  obtain rfl := ext e
  exact Bicategory.Equivalence.id _

variable (e : ∀ i M, P.prop i M ↔ Q.prop i M)

@[simp] theorem equivalenceOfIff_hom :
    (equivalenceOfIff e).hom = ιOfLE (fun i M ↦ (e i M).mp) := by
  obtain rfl := ext e
  rw [ιOfLE_refl]
  rfl

@[simp] theorem equivalenceOfIff_inv :
    (equivalenceOfIff e).inv = ιOfLE (fun i M ↦ (e i M).mpr) := by
  obtain rfl := ext e
  rw [ιOfLE_refl]
  rfl

private theorem eqToIso_hom_app {G : B ⥤ᵖ Cat.{v, u}} {η θ : G ⟶ F} (h : η = θ) (i : B) :
    (eqToIso h).hom.as.app i = eqToHom (congrArg (fun τ ↦ StrongTrans.app τ i) h) := by
  subst h
  rfl

/-- The unit is the canonical identification with the composite of the inclusions. -/
@[simp] theorem equivalenceOfIff_unit :
    (equivalenceOfIff e).unit = eqToIso (by simp) := by
  obtain rfl := ext e
  ext i M
  rw [eqToIso_hom_app, Cat.eqToHom_app]
  rfl

/-- The counit is the canonical identification of the reverse composite with the identity. -/
@[simp] theorem equivalenceOfIff_counit :
    (equivalenceOfIff e).counit = eqToIso (by simp) := by
  obtain rfl := ext e
  ext i M
  rw [eqToIso_hom_app, Cat.eqToHom_app]
  rfl

end CategoryTheory.Pseudofunctor.ObjectProperty
