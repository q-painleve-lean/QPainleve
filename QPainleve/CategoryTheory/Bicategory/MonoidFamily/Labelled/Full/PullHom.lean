/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Forget
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Projection of labelled isomorphisms between pullbacks
-/

public noncomputable section

open CategoryTheory Bicategory Limits Opposite
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w w'

namespace CategoryTheory.Pseudofunctor.MonoidFamily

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

variable {B : Type*} [Category* B] {F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v, max u v w w'}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    [∀ X, Balanced (F.obj X)] [∀ X, HasImages (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [F.HasMonoidalComparisons]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (A : MonoidFamily F) {I : Type w} {G : Type w'} {Y : B}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- On a common base, projection of an isomorphism between pullbacks
retains its underlying forward map, up to the object identifications. -/
theorem forgetLabelsAndAction_mapPullHom {X Z : B} {p : X ⟶ Y} {q : X ⟶ Z}
    {M : P.Obj (O Y)} {N : P.Obj (O Z)}
    (a : (P.fullsubcategory.map p.op.toLoc).toFunctor.obj M ⟶
      (P.fullsubcategory.map q.op.toLoc).toFunctor.obj N) :
    (forgetLabelsAndAction.{u,v,w,w'} A P).mapPullHom a ≫
        (F.map q.op.toLoc).toFunctor.map (eqToHom (forgetLabelsAndAction_obj.{u,v,w,w'} A P N)) =
      (F.map p.op.toLoc).toFunctor.map (eqToHom (forgetLabelsAndAction_obj.{u,v,w,w'} A P M)) ≫
        a.hom.iso.hom.hom := by
  erw [StrongTrans.mapPullHom_def, forgetLabelsAndAction_naturality_inv_app,
    forgetLabelsAndAction_naturality_hom_app, forgetLabelsAndAction_map,
    eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  erw [eqToHom_refl, Category.comp_id]
  rfl

end CategoryTheory.Pseudofunctor.MonoidFamily
