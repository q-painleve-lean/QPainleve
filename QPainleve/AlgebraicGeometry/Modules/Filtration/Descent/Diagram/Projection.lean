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

@[simp] theorem underlyingSheaves_obj (M : P.Obj (O Y)) :
    ((underlyingSheaves.{u,v,w} P).app (O Y)).toFunctor.obj M = M.obj.W.X := by
  unfold underlyingSheaves
  erw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    forgetLabelsOfProperty_app_toFunctor, forget_app_toFunctor]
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

/-- Change the chosen representatives of the source and target of a
compatible family. -/
private theorem changeObjects {Y : Scheme.{u}} {T : J → Scheme.{u}} {g : ∀ i, T i ⟶ Y}
    {M N M' N' : Y.Modules} {a : ∀ i, (pullback (g i)).obj M ⟶ (pullback (g i)).obj N}
    (h : MapsAgreeOnOverlaps g a) (hM : M = M') (hN : N = N')
    (b : ∀ i, (pullback (g i)).obj M' ⟶ (pullback (g i)).obj N')
    (hb : ∀ i, a i ≫ (pullback (g i)).map (eqToHom hN) =
      (pullback (g i)).map (eqToHom hM) ≫ b i) :
    MapsAgreeOnOverlaps g b := by
  subst M' N'
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at hb
  exact (funext hb : a = b) ▸ h

theorem labelled_mapsAgreeOnOverlaps {M N : P.Obj (O Y)}
    (a : (P.fullsubcategory.toDescentData f).obj M ⟶ (P.fullsubcategory.toDescentData f).obj N) :
    MapsAgreeOnOverlaps (fun i ↦ (f i).left) (M := M.obj.W.X) (N := N.obj.W.X)
      (fun i ↦ (a.hom i).hom.iso.hom.hom) := by
  refine changeObjects (mapsAgreeOnOverlaps_of_descentHom f (underlyingSheaves.{u,v,w} P) a)
    (underlyingSheaves_obj.{u,v,w} P M) (underlyingSheaves_obj.{u,v,w} P N) _ ?_
  exact fun i ↦ underlyingSheaves_mapPullHom.{u,v,w} P (a.hom i)

end AlgebraicGeometry.Scheme.Modules.Filtration
