/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.NatTrans.IsoLocus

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
def equivalenceOfIsoLocus : P.FullSubcategory ≌ S.FullSubcategory where
  functor := S.lift (P.ι ⋙ L) (fun X ↦ hL X.obj X.property)
  inverse := P.lift (S.ι ⋙ R) (fun Y ↦ hR Y.obj Y.property)
  unitIso := NatIso.ofComponents (fun X ↦
    have := (adj.unit.isoLocus_iff X.obj).mp (hu _ X.property)
    P.isoMk (asIso (adj.unit.app X.obj)))
    (fun f ↦ P.hom_ext (adj.unit.naturality f.hom))
  counitIso := NatIso.ofComponents (fun Y ↦
    have := (adj.counit.isoLocus_iff Y.obj).mp (hc _ Y.property)
    S.isoMk (asIso (adj.counit.app Y.obj)))
    (fun f ↦ S.hom_ext (adj.counit.naturality f.hom))
  functor_unitIso_comp X := S.hom_ext (adj.left_triangle_components X.obj)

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
lemma equivalenceOfIsoLocus_unitIso_hom_app_hom (X : P.FullSubcategory) :
    ((E).unitIso.hom.app X).hom =
      adj.unit.app X.obj ≫ eqToHom (by simp) := by
  simp [equivalenceOfIsoLocus]

@[reassoc]
lemma equivalenceOfIsoLocus_counitIso_hom_app_hom (Y : S.FullSubcategory) :
    ((E).counitIso.hom.app Y).hom =
      eqToHom (by simp) ≫ adj.counit.app Y.obj := by
  change adj.counit.app Y.obj = eqToHom (rfl : L.obj (R.obj Y.obj) = _) ≫ adj.counit.app Y.obj
  simp

end CategoryTheory.Adjunction
