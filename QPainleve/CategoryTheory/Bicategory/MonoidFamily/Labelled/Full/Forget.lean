/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Forget
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Projection of a full subpseudofunctor of labelled modules
-/

public noncomputable section

open CategoryTheory Bicategory Limits
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w w'

namespace CategoryTheory.Pseudofunctor.MonoidFamily

section

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, max u w w'}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (A : MonoidFamily F) {I : Type w} {G : Type w'} {X Y : LocallyDiscrete B}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

/-- Restrict the projection to modules to any reindexing-stable property. -/
def forgetLabelsOfProperty : P.fullsubcategory ⟶ A.modules :=
  P.ι ≫ forgetLabels.{u,v,w,w'} A I G

theorem forgetLabelsOfProperty_app_toFunctor (X : LocallyDiscrete B) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor =
      (P.prop X).ι ⋙ Labelled.forget := by
  erw [forgetLabelsOfProperty, StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    forgetLabels_app_toFunctor]
  rfl

instance faithful_forgetLabelsOfProperty_app (X : LocallyDiscrete B) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor.Faithful := by
  rw [forgetLabelsOfProperty_app_toFunctor]
  refine @Functor.Faithful.comp _ _ _ _ _ _ _ _ ?_ ?_
  · exact ObjectProperty.faithful_ι _
  · exact Labelled.instFaithfulForget (I := I) (G := G) (B := (A.obj X).X)

@[simp] theorem forgetLabelsOfProperty_app_obj (M : P.Obj X) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor.obj M = M.obj.W := by
  rw [forgetLabelsOfProperty_app_toFunctor]
  rfl

@[simp] theorem forgetLabelsOfProperty_app_map {M N : P.Obj X} (a : M ⟶ N) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).app X).toFunctor.map a =
      eqToHom (forgetLabelsOfProperty_app_obj.{u,v,w,w'} A P M) ≫ a.hom.iso.hom ≫
        eqToHom (forgetLabelsOfProperty_app_obj.{u,v,w,w'} A P N).symm := by
  exact Functor.congr_hom (forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'} A P X) a

@[simp] theorem forgetLabelsOfProperty_naturality_hom_app (f : X ⟶ Y)
    (M : P.Obj X) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).naturality f).hom.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'},
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'}]
        rfl) := by
  unfold forgetLabelsOfProperty
  erw [StrongTrans.comp_naturality_hom_app]
  erw [forgetLabels_naturality_hom_app.{u,v,w,w'},
    show ((P.ι.naturality f).hom.toNatTrans.app M) = 𝟙 _ from rfl,
    Functor.map_id, Category.id_comp]
  rfl

@[simp] theorem forgetLabelsOfProperty_naturality_inv_app (f : X ⟶ Y)
    (M : P.Obj X) :
    ((forgetLabelsOfProperty.{u,v,w,w'} A P).naturality f).inv.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor,
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'},
          forgetLabelsOfProperty_app_toFunctor.{u,v,w,w'}]
        rfl) := by
  unfold forgetLabelsOfProperty
  erw [StrongTrans.comp_naturality_inv_app]
  erw [forgetLabels_naturality_inv_app.{u,v,w,w'},
    show ((P.ι.naturality f).inv.toNatTrans.app M) = 𝟙 _ from rfl,
    Functor.map_id, Category.comp_id]
  rfl

end

section

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, max u v w w'}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (A : MonoidFamily F) {I : Type w} {G : Type w'} {X Y : LocallyDiscrete B}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

/-- Forget the labels and the scalar action on a reindexing-stable full
subcategory of labelled modules. -/
def forgetLabelsAndAction : P.fullsubcategory ⟶ F :=
  forgetLabelsOfProperty.{max u v,v,w,w'} A P ≫
    Pseudofunctor.MonoidFamily.forget.{max u w w',v} A

theorem forgetLabelsAndAction_app_toFunctor (Y : LocallyDiscrete B) :
    ((forgetLabelsAndAction.{u,v,w,w'} A P).app Y).toFunctor =
      ((P.prop Y).ι ⋙ Labelled.forget) ⋙ Mod.forget (A.obj Y).X := by
  unfold forgetLabelsAndAction
  erw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    forgetLabelsOfProperty_app_toFunctor, forget_app_toFunctor]
  rfl

instance faithful_forgetLabelsAndAction_app (X : LocallyDiscrete B) :
    ((forgetLabelsAndAction.{u,v,w,w'} A P).app X).toFunctor.Faithful := by
  rw [forgetLabelsAndAction_app_toFunctor,
    ← forgetLabelsOfProperty_app_toFunctor.{max u v,v,w,w'} A P X]
  exact @Functor.Faithful.comp _ _ _ _ _ _ _ _
    (faithful_forgetLabelsOfProperty_app.{max u v,v,w,w'} A P X) Mod.forget_faithful

@[simp] theorem forgetLabelsAndAction_obj (M : P.Obj Y) :
    ((forgetLabelsAndAction.{u,v,w,w'} A P).app Y).toFunctor.obj M = M.obj.W.X :=
  Functor.congr_obj (forgetLabelsAndAction_app_toFunctor.{u,v,w,w'} A P Y) M

@[simp] theorem forgetLabelsAndAction_map {M N : P.Obj Y} (a : M ⟶ N) :
    ((forgetLabelsAndAction.{u,v,w,w'} A P).app Y).toFunctor.map a =
      eqToHom (forgetLabelsAndAction_obj.{u,v,w,w'} A P M) ≫ a.hom.iso.hom.hom ≫
        eqToHom (forgetLabelsAndAction_obj.{u,v,w,w'} A P N).symm := by
  exact Functor.congr_hom (forgetLabelsAndAction_app_toFunctor.{u,v,w,w'} A P Y) a

@[simp] theorem forgetLabelsAndAction_naturality_hom_app (g : X ⟶ Y)
    (M : P.Obj X) :
    ((forgetLabelsAndAction.{u,v,w,w'} A P).naturality g).hom.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
        erw [forgetLabelsAndAction_app_toFunctor.{u,v,w,w'},
          forgetLabelsAndAction_app_toFunctor.{u,v,w,w'}]
        rfl) := by
  unfold forgetLabelsAndAction
  erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    forgetLabelsOfProperty_naturality_hom_app, forget_naturality_hom_app,
    eqToHom_map, eqToHom_trans]
  rfl

@[simp] theorem forgetLabelsAndAction_naturality_inv_app (g : X ⟶ Y)
    (M : P.Obj X) :
    ((forgetLabelsAndAction.{u,v,w,w'} A P).naturality g).inv.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
        erw [forgetLabelsAndAction_app_toFunctor.{u,v,w,w'},
          forgetLabelsAndAction_app_toFunctor.{u,v,w,w'}]
        rfl) := by
  unfold forgetLabelsAndAction
  erw [Pseudofunctor.StrongTrans.comp_naturality_inv_app,
    forgetLabelsOfProperty_naturality_inv_app, forget_naturality_inv_app,
    eqToHom_map, eqToHom_trans]
  rfl

end

end CategoryTheory.Pseudofunctor.MonoidFamily
