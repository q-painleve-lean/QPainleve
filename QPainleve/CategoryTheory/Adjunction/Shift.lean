/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-! # Shift compatibility of adjunctions restricted to full subcategories -/

public section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (a : L ⊣ R) {P : ObjectProperty C} {Q : ObjectProperty D}
    (hL : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ L).obj X))
    (hR : ∀ Y : Q.FullSubcategory, P ((Q.ι ⋙ R).obj Y))
    (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A]
    [P.IsStableUnderShift A] [Q.IsStableUnderShift A]
    [L.CommShift A] [R.CommShift A] [a.CommShift A]

instance : (a.fullSubcategory hL hR).CommShift A := by
  apply Adjunction.CommShift.mk'
  let F := Q.lift (P.ι ⋙ L) hL
  let e := Q.liftCompιIso (P.ι ⋙ L) hL
  let d := P.liftCompιIso (Q.ι ⋙ R) hR
  have he : NatTrans.CommShift e.hom A := Q.commShift_liftCompιIso_hom _ _
  have hd : NatTrans.CommShift d.hom A := P.commShift_liftCompιIso_hom _ _
  have h : whiskerRight (a.fullSubcategory hL hR).unit P.ι =
      P.ι.leftUnitor.hom ≫ P.ι.rightUnitor.inv ≫ whiskerLeft P.ι a.unit ≫
      (associator P.ι L R).inv ≫ whiskerRight e.inv R ≫
      (associator F Q.ι R).hom ≫ whiskerLeft F d.inv ≫
      (associator F _ P.ι).inv := by
    ext X
    simp [F, e, d, ObjectProperty.liftCompιIso]
  have : NatTrans.CommShift (whiskerRight (a.fullSubcategory hL hR).unit P.ι) A := by
    rw [h]
    infer_instance
  exact NatTrans.CommShift.of_comp_faithful (G := P.ι)

end CategoryTheory.Adjunction
