/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Intersection
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import QPainleve.AlgebraicGeometry.Modules.Labelled.Window.Line
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Lift

/-! # The common line of a family of ray diagrams -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod.Labelled.Restricted
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type v} {n : I → ℕ}
    (P : (A.labelled (RayIndex n) Unit).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ X : C, ∀ M : (labelledPropertyAt P X).FullSubcategory,
      Window 1 (fun i ↦ filtration M.obj i 0))
    {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "R" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)

/-- The common line in the family of groupoids of invertible sheaves, with its
pullback isomorphisms. -/
def commonLine : P.fullsubcategory ⟶ (linesOn S).fullsubcategory.core :=
  have : ∀ i, IsGroupoid (P.fullsubcategory.obj i) := fun i ↦
    inferInstanceAs (IsGroupoid (R i.as.unop))
  ((linesOn S).lift (intersectionLine.{u,v} P h)
    fun _ M ↦ intersectionLine_invertible.{u,v} P h M).toCore

/-- Forgetting the line structure gives the intersection module. -/
@[simp] theorem commonLine_obj (M : R X) :
    (((commonLine.{u,v} P h).app (O X)).toFunctor.obj M).of.obj =
      ((intersectionLine.{u,v} P h).app (O X)).toFunctor.obj M := (rfl)

/-- The underlying morphism is the restriction to the intersection. -/
@[simp] theorem commonLine_map {M N : R X} (a : M ⟶ N) :
    (((commonLine.{u,v} P h).app (O X)).toFunctor.map a).iso.hom.hom =
      eqToHom (commonLine_obj.{u,v} P h M) ≫
        ((intersectionLine.{u,v} P h).app (O X)).toFunctor.map a ≫
          eqToHom (commonLine_obj.{u,v} P h N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- On each fibre the common line is the line of the integer labels at zero. -/
theorem commonLine_app_toFunctor (X : C) :
    ((commonLine.{u,v} P h).app (O X)).toFunctor =
      (labelledPropertyAt P X).windowLine (integerLabels n) 0
        (fun M ↦ (congrArg (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _)
          (CategoryTheory.Functor.congr_obj
            (intersectionLine_app_eq_select.{u,v} P h X) M)).mp
          (intersectionLine_invertible.{u,v} P h M)) := by
  exact ObjectProperty.eq_windowLine (A := (algebraAt A X).X) (labelledPropertyAt P X)
    (integerLabels n) 0 _ _ (intersectionLine_app_eq_select.{u,v} P h X)

/-- On the underlying modules the pullback isomorphism is the canonical
base-change map of the intersection. -/
@[simp] theorem commonLine_naturality_hom_app (f : X ⟶ Y) (M : R Y) :
    (((commonLine.{u,v} P h).naturality f.op.toLoc).hom.toNatTrans.app M).iso.hom.hom =
      eqToHom (commonLine_obj.{u,v} P h ((windowTransition P f).obj M)) ≫
        ((intersectionLine.{u,v} P h).naturality f.op.toLoc).hom.toNatTrans.app M ≫
          eqToHom (congrArg (pullback (S.map f)).obj (commonLine_obj.{u,v} P h M).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- The inverse comparison on underlying modules. -/
@[simp] theorem commonLine_naturality_inv_app (f : X ⟶ Y) (M : R Y) :
    (((commonLine.{u,v} P h).naturality f.op.toLoc).inv.toNatTrans.app M).iso.hom.hom =
      eqToHom (congrArg (pullback (S.map f)).obj (commonLine_obj.{u,v} P h M)) ≫
        ((intersectionLine.{u,v} P h).naturality f.op.toLoc).inv.toNatTrans.app M ≫
          eqToHom (commonLine_obj.{u,v} P h ((windowTransition P f).obj M)).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram
