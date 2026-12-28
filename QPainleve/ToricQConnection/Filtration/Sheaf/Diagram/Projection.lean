/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Forget
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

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
def forget : P ⟶ A.modules :=
  (E.property w d e).ι ≫ Pseudofunctor.MonoidFamily.forgetLabels.{max u v + 1, max u v, v, 0} A I ℤ

/-- Each component projects from the full subgroupoid and then forgets the steps. -/
theorem forget_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((E.forget.{u,v} w d e).app X).toFunctor =
      ((E.property w d e).prop X).ι ⋙ Labelled.forget := by
  erw [forget, Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
    Pseudofunctor.MonoidFamily.forgetLabels_app_toFunctor]
  rfl

/-- The underlying module of the projection. -/
@[simp] theorem forget_app_obj (M : F X) :
    ((E.forget.{u,v} w d e).app (O X)).toFunctor.obj M = M.obj.W := by
  rw [forget_app_toFunctor]
  rfl

/-- On arrows the projection takes the forward map of the module isomorphism. -/
@[simp] theorem forget_app_map {M N : F X} (a : M ⟶ N) :
    ((E.forget.{u,v} w d e).app (O X)).toFunctor.map a =
      eqToHom (E.forget_app_obj.{u,v} w d e M) ≫ a.hom.iso.hom ≫
        eqToHom (E.forget_app_obj.{u,v} w d e N).symm := by
  have h := (eqToHom (E.forget_app_toFunctor.{u,v} w d e (O X))).naturality a
  erw [eqToHom_app, eqToHom_app] at h
  exact (comp_eqToHom_iff _ _ _).mp h

@[simp] theorem forget_naturality_hom_app (f : X ⟶ Y) (M : F Y) :
    (((E.forget.{u,v} w d e).naturality f.op.toLoc).hom.toNatTrans.app M).hom =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor, forget_app_toFunctor.{u,v},
          forget_app_toFunctor.{u,v}]
        rfl) := by
  unfold forget
  erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  erw [Pseudofunctor.MonoidFamily.forgetLabels_naturality_hom_app.{max u v + 1,max u v,v,0},
    show (((E.property w d e).ι.naturality f.op.toLoc).hom.toNatTrans.app M) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact eqToHom_map (Mod.forget _) _

@[simp] theorem forget_naturality_inv_app (f : X ⟶ Y) (M : F Y) :
    (((E.forget.{u,v} w d e).naturality f.op.toLoc).inv.toNatTrans.app M).hom =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor, forget_app_toFunctor.{u,v},
          forget_app_toFunctor.{u,v}]
        rfl) := by
  unfold forget
  erw [Pseudofunctor.StrongTrans.comp_naturality_inv_app]
  erw [Pseudofunctor.MonoidFamily.forgetLabels_naturality_inv_app.{max u v + 1,max u v,v,0},
    show (((E.property w d e).ι.naturality f.op.toLoc).inv.toNatTrans.app M) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.comp_id]
  exact eqToHom_map (Mod.forget _) _

instance (X : LocallyDiscrete Cᵒᵖ) : ((E.forget.{u,v} w d e).app X).toFunctor.Faithful := by
  rw [forget_app_toFunctor]
  refine @Functor.Faithful.comp _ _ _ _ _ _ _ _ ?_ ?_
  · exact ObjectProperty.faithful_ι _
  · exact Labelled.instFaithfulForget (I := I) (G := ℤ) (B := (algebraAt A X.as.unop).X)

end Diagram

end AlgebraicGeometry.Scheme.Modules.Filtration
