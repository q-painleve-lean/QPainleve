/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.NatTrans.IsoLocus
import TauCeti.CategoryTheory.Adjunction.Restrict

/-! # Restricting an adjunction to subcategories with invertible unit and counit -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (P : ObjectProperty C) (S : ObjectProperty D)
    (hL : P ≤ S.inverseImage L) (hR : S ≤ P.inverseImage R)
    (hu : P ≤ adj.unit.isoLocus) (hc : S ≤ adj.counit.isoLocus)

/-- Restrict an adjunction to full subcategories on which both comparisons
are invertible. -/
def equivalenceOfIsoLocus : P.FullSubcategory ≌ S.FullSubcategory :=
  let a := adj.fullSubcategory (P := P) (Q := S)
    (fun X ↦ hL X.obj X.property) (fun Y ↦ hR Y.obj Y.property)
  have (X : P.FullSubcategory) : IsIso (a.unit.app X) := by
    erw [← ObjectProperty.isIso_hom_iff, fullSubcategory_unit_app_hom]
    exact (adj.unit.isoLocus_iff X.obj).mp (hu _ X.property)
  have (Y : S.FullSubcategory) : IsIso (a.counit.app Y) := by
    erw [← ObjectProperty.isIso_hom_iff, fullSubcategory_counit_app_hom]
    exact (adj.counit.isoLocus_iff Y.obj).mp (hc _ Y.property)
  a.toEquivalence

local notation "E" => equivalenceOfIsoLocus adj P S hL hR hu hc

@[simp]
lemma equivalenceOfIsoLocus_functor_comp_ι :
    (E).functor ⋙ S.ι = P.ι ⋙ L := by rfl

@[simp]
lemma equivalenceOfIsoLocus_inverse_comp_ι :
    (E).inverse ⋙ P.ι = S.ι ⋙ R := by rfl

@[simp]
lemma equivalenceOfIsoLocus_functor_obj_obj (X : P.FullSubcategory) :
    ((E).functor.obj X).obj = L.obj X.obj := by rfl

@[simp]
lemma equivalenceOfIsoLocus_inverse_obj_obj (Y : S.FullSubcategory) :
    ((E).inverse.obj Y).obj = R.obj Y.obj := by rfl

@[reassoc]
lemma equivalenceOfIsoLocus_functor_map_hom {X X' : P.FullSubcategory} (f : X ⟶ X') :
    ((E).functor.map f).hom =
      eqToHom (by simp) ≫ L.map f.hom ≫ eqToHom (by simp) := by
  unfold equivalenceOfIsoLocus
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[reassoc]
lemma equivalenceOfIsoLocus_inverse_map_hom {Y Y' : S.FullSubcategory} (f : Y ⟶ Y') :
    ((E).inverse.map f).hom =
      eqToHom (by simp) ≫ R.map f.hom ≫ eqToHom (by simp) := by
  unfold equivalenceOfIsoLocus
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[reassoc]
lemma equivalenceOfIsoLocus_unitIso_hom_app_hom (X : P.FullSubcategory) :
    ((E).unitIso.hom.app X).hom =
      adj.unit.app X.obj ≫ eqToHom (by simp) := by
  simp only [equivalenceOfIsoLocus, Functor.comp_obj, Functor.id_obj]
  erw [fullSubcategory_unit_app_hom, eqToHom_refl, Category.comp_id]

@[reassoc]
lemma equivalenceOfIsoLocus_counitIso_hom_app_hom (Y : S.FullSubcategory) :
    ((E).counitIso.hom.app Y).hom =
      eqToHom (by simp) ≫ adj.counit.app Y.obj := by
  simp only [equivalenceOfIsoLocus, Functor.comp_obj, Functor.id_obj]
  erw [fullSubcategory_counit_app_hom, eqToHom_refl, Category.id_comp]

end CategoryTheory.Adjunction
