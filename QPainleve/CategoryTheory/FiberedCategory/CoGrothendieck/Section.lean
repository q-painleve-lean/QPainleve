/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Sections of the contravariant Grothendieck construction on a slice -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

variable {C : Type*} [Category* C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {B : C}
    (c : ∀ {U : C}, (U ⟶ B) → (F.obj ⟨op U⟩))
    (e : ∀ {U V : C} (f : U ⟶ V) (x : V ⟶ B),
      c (f ≫ x) ≅ (F.map f.op.toLoc).toFunctor.obj (c x))
    (hi : ∀ {U : C} (x : U ⟶ B), (e (𝟙 U) x).hom ≫
      (F.mapId ⟨op U⟩).hom.toNatTrans.app (c x) = eqToHom (congrArg c (Category.id_comp x)))
    (hc : ∀ {U V W : C} (g : V ⟶ W) (f : U ⟶ V) (x : W ⟶ B), (e (f ≫ g) x).hom ≫
      (F.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app (c x) =
        eqToHom (congrArg c (Category.assoc f g x)) ≫ (e f (g ≫ x)).hom ≫
          (F.map f.op.toLoc).toFunctor.map (e g x).hom)

/-- A family with coherent pullback isomorphisms gives a functor
on the slice over its parameter object. -/
@[expose, simps obj_base obj_fiber map_base map_fiber] def sectionOver : Over B ⥤ ∫ᶜ F where
  obj X := ⟨X.left, c X.hom⟩
  map {X Y} f := ⟨f.left, eqToHom (congrArg c (Over.w f).symm) ≫ (e f.left Y.hom).hom⟩
  map_id X := by
    refine Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id, categoryStruct_id_fiber]
    erw [← cancel_mono ((F.mapId ⟨op X.left⟩).hom.toNatTrans.app (c X.hom))]
    erw [Category.assoc, hi, eqToHom_trans, eqToHom_refl, Cat.Hom.inv_hom_id_toNatTrans_app]
    rfl
  map_comp {X Y Z} f g := by
    refine Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id, categoryStruct_comp_fiber]
    erw [← cancel_mono ((F.mapComp g.left.op.toLoc f.left.op.toLoc).hom.toNatTrans.app (c Z.hom))]
    dsimp only [Over.comp_left]
    erw [Category.assoc, hc, eqToHom_trans_assoc]
    simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
      Functor.map_comp, eqToHom_map]
    have hn (a b : Y.left ⟶ B) (h : a = b) :
        (e f.left a).hom ≫ eqToHom (congrArg (F.map f.left.op.toLoc).toFunctor.obj
          (congrArg c h)) = eqToHom (congrArg (fun x ↦ c (f.left ≫ x)) h) ≫ (e f.left b).hom := by
      subst b
      simp
    erw [Category.comp_id, ← Category.assoc (e f.left Y.hom).hom,
      hn _ _ (Over.w g).symm]
    simp only [Category.assoc, eqToHom_trans_assoc]

end CategoryTheory.Pseudofunctor.CoGrothendieck
