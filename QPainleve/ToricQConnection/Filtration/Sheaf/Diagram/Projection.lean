/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Forget

/-!
# Projection of the filtered groupoids to the modules with action

Forgetting the filtration factors through the labelled module groupoids.
The components are faithful, so equality of arrows can be checked after
forgetting the steps.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I : Type v} {D : Type*} {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

namespace Diagram

variable {A} (E : Diagram A I D) (w : D → I → ℤ) [Fintype I] (d : I → ℤ) (e : ℤ)

local notation "F" => E.Fibre w d e
local notation "P" => E.filtered w d e

/-- The strong transformation retaining the action but forgetting the filtration. -/
@[expose] def forget : P ⟶ A.modules :=
  (E.property w d e).ι ≫ Pseudofunctor.MonoidFamily.forgetLabels.{max u v + 1, max u v, v, 0} A I ℤ

/-- The underlying module of the projection. -/
@[simp] theorem forget_app_obj (M : F X) :
    ((E.forget.{u,v} w d e).app (O X)).toFunctor.obj M = M.obj.W := by
  rfl

/-- On arrows the projection takes the forward map of the module isomorphism. -/
@[simp] theorem forget_app_map {M N : F X} (a : M ⟶ N) :
    ((E.forget.{u,v} w d e).app (O X)).toFunctor.map a = a.hom.iso.hom := by
  rfl

@[simp] theorem forget_naturality_hom_app (f : X ⟶ Y) (M : F Y) :
    (((E.forget.{u,v} w d e).naturality f.op.toLoc).hom.toNatTrans.app M).hom =
      𝟙 ((pullback (S.map f)).obj M.obj.W.X) := by rfl

@[simp] theorem forget_naturality_inv_app (f : X ⟶ Y) (M : F Y) :
    (((E.forget.{u,v} w d e).naturality f.op.toLoc).inv.toNatTrans.app M).hom =
      𝟙 ((pullback (S.map f)).obj M.obj.W.X) := by rfl

instance (X : LocallyDiscrete Cᵒᵖ) : ((E.forget.{u,v} w d e).app X).toFunctor.Faithful where
  map_injective h := by
    apply ObjectProperty.hom_ext
    apply Labelled.hom_ext
    apply Iso.ext
    exact h

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
