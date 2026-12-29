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
