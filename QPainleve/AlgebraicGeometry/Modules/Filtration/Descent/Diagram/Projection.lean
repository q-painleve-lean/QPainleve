/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Forget
public import QPainleve.AlgebraicGeometry.Modules.Descent.Overlap.Slice

/-! # Descent morphisms of labelled modules over a scheme -/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Scheme.{max u v w}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {G : Type w} (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)
open Pseudofunctor.MonoidFamily

/-- Projection of a full groupoid of labelled modules to the underlying
sheaves, forgetting both the labels and the scalar action. -/
def underlyingSheaves : P.fullsubcategory ⟶ overDiagram (Over.forget B) :=
  forgetLabelsOfProperty.{max u v w + 1, max u v w, v, w} A P ≫
    Pseudofunctor.MonoidFamily.forget.{max u v w + 1, max u v w} A

theorem underlyingSheaves_app_toFunctor (Y : Over B) :
    ((underlyingSheaves.{u,v,w} P).app (O Y)).toFunctor =
      ((P.prop (O Y)).ι ⋙ Labelled.forget) ⋙ Mod.forget (A.obj (O Y)).X := by
  unfold underlyingSheaves
  erw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    forgetLabelsOfProperty_app_toFunctor, forget_app_toFunctor]
  rfl

@[simp] theorem underlyingSheaves_obj (M : P.Obj (O Y)) :
    ((underlyingSheaves.{u,v,w} P).app (O Y)).toFunctor.obj M = M.obj.W.X :=
  Functor.congr_obj (underlyingSheaves_app_toFunctor.{u,v,w} P Y) M

@[simp] theorem underlyingSheaves_map {M N : P.Obj (O Y)} (a : M ⟶ N) :
    ((underlyingSheaves.{u,v,w} P).app (O Y)).toFunctor.map a =
      eqToHom (underlyingSheaves_obj.{u,v,w} P M) ≫ a.hom.iso.hom.hom ≫
        eqToHom (underlyingSheaves_obj.{u,v,w} P N).symm := by
  exact Functor.congr_hom (underlyingSheaves_app_toFunctor.{u,v,w} P Y) a

@[simp] theorem underlyingSheaves_naturality_hom_app {X : Over B} (g : X ⟶ Y)
    (M : P.Obj (O Y)) :
    ((underlyingSheaves.{u,v,w} P).naturality g.op.toLoc).hom.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
        erw [underlyingSheaves_app_toFunctor.{u,v,w}, underlyingSheaves_app_toFunctor.{u,v,w}]
        rfl) := by
  unfold underlyingSheaves
  erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    forgetLabelsOfProperty_naturality_hom_app, forget_naturality_hom_app,
    eqToHom_map, eqToHom_trans]
  rfl

@[simp] theorem underlyingSheaves_naturality_inv_app {X : Over B} (g : X ⟶ Y)
    (M : P.Obj (O Y)) :
    ((underlyingSheaves.{u,v,w} P).naturality g.op.toLoc).inv.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor]
        erw [underlyingSheaves_app_toFunctor.{u,v,w}, underlyingSheaves_app_toFunctor.{u,v,w}]
        rfl) := by
  unfold underlyingSheaves
  erw [Pseudofunctor.StrongTrans.comp_naturality_inv_app,
    forgetLabelsOfProperty_naturality_inv_app, forget_naturality_inv_app,
    eqToHom_map, eqToHom_trans]
  rfl

/-- On any common test scheme the projection retains the forward sheaf
map of the given labelled isomorphism, with the indicated identifications. -/
theorem underlyingSheaves_mapPullHom {X Z : Over B} {p : X ⟶ Y} {q : X ⟶ Z}
    {M : P.Obj (O Y)} {N : P.Obj (O Z)}
    (a : (P.fullsubcategory.map p.op.toLoc).toFunctor.obj M ⟶
      (P.fullsubcategory.map q.op.toLoc).toFunctor.obj N) :
    (underlyingSheaves.{u,v,w} P).mapPullHom a ≫
        (pullback q.left).map (eqToHom (underlyingSheaves_obj.{u,v,w} P N)) =
      (pullback p.left).map (eqToHom (underlyingSheaves_obj.{u,v,w} P M)) ≫
        a.hom.iso.hom.hom := by
  unfold underlyingSheaves
  erw [Pseudofunctor.StrongTrans.comp_mapPullHom, Pseudofunctor.StrongTrans.mapPullHom_def,
    Pseudofunctor.StrongTrans.mapPullHom_def, forget_naturality_inv_app,
    forget_naturality_hom_app, forgetLabelsOfProperty_naturality_inv_app,
    forgetLabelsOfProperty_naturality_hom_app, forgetLabelsOfProperty_app_map,
    Functor.congr_hom (forget_app_toFunctor.{max u v w + 1, max u v w} A (O X))]
  repeat' erw [CategoryTheory.Functor.map_comp]
  repeat' erw [eqToHom_map]
  simp only [eqToHom_trans, Category.assoc, eqToHom_trans_assoc]
  erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

theorem labelled_mapsAgreeOnOverlaps {M N : P.Obj (O Y)}
    (a : (P.fullsubcategory.toDescentData f).obj M ⟶ (P.fullsubcategory.toDescentData f).obj N) :
    MapsAgreeOnOverlaps (fun i ↦ (f i).left) (M := M.obj.W.X) (N := N.obj.W.X)
      (fun i ↦ (a.hom i).hom.iso.hom.hom) := by
  refine (mapsAgreeOnOverlaps_of_descentHom f (underlyingSheaves.{u,v,w} P) a).changeObjects
    (underlyingSheaves_obj.{u,v,w} P M) (underlyingSheaves_obj.{u,v,w} P N) _ ?_
  exact fun i ↦ underlyingSheaves_mapPullHom.{u,v,w} P (a.hom i)

end AlgebraicGeometry.Scheme.Modules.Filtration
