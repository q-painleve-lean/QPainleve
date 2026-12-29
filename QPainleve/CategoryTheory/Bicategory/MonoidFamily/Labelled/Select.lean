/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Select
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor

/-! # Selecting steps over the base category -/

public noncomputable section

open CategoryTheory Bicategory Limits
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w w' z z'

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, max u w w' z z'}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (A : MonoidFamily F) {I : Type w} {G : Type w'} {J : Type z} {H : Type z'}
    (σ : J → H → I × G) {X Y : LocallyDiscrete B}

/-- Selecting labels commutes with the image of every step under pullback.
No monicity of the pullback of a step inclusion is needed. -/
@[expose] def selectLabels : A.labelled I G ⟶ A.labelled J H :=
  StrongTrans.ofComponents (F := A.labelled I G) (H := A.labelled J H)
    (fun _ ↦ Labelled.select σ) (fun _ ↦ Iso.refl _)
    (fun _ M ↦ (Category.id_comp _).trans (Labelled.hom_ext
      ((A.labelled_mapId_hom_app_iso ((Labelled.select σ).obj M)).trans
        (A.labelled_mapId_hom_app_iso M).symm)))
    (fun f g M ↦ Category.comp_eq_comp_comp_of_eq_id rfl rfl
      (((A.labelled J H).map g).toFunctor.map_id _) (Labelled.hom_ext
        ((A.labelled_mapComp_hom_app_iso f g M).trans
          (A.labelled_mapComp_hom_app_iso f g ((Labelled.select σ).obj M)).symm)))

@[simp] theorem selectLabels_app_toFunctor (X : LocallyDiscrete B) :
    ((selectLabels.{u,v,w,w',z,z'} A σ).app X).toFunctor =
      Labelled.select (A := (A.obj X).X) σ := by rfl

@[simp] theorem selectLabels_naturality_hom_app (f : X ⟶ Y) (M : Labelled I G (A.obj X).X) :
    ((selectLabels.{u,v,w,w',z,z'} A σ).naturality f).hom.toNatTrans.app M = 𝟙 _ := by rfl

@[simp] theorem selectLabels_naturality_inv_app (f : X ⟶ Y) (M : Labelled I G (A.obj X).X) :
    ((selectLabels.{u,v,w,w',z,z'} A σ).naturality f).inv.toNatTrans.app M = 𝟙 _ := by rfl

end CategoryTheory.Pseudofunctor.MonoidFamily
