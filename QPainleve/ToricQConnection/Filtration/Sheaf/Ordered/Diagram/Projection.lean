/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Forget

/-!
# Projection of the ordered groupoids to the modules with action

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

namespace OrderedDiagram

variable {A} {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

local notation "F" => E.Fibre w d
local notation "P" => E.ordered w d

/-- The strong transformation retaining the action but forgetting the filtration. -/
def forget : P ⟶ A.modules :=
  Pseudofunctor.MonoidFamily.forgetLabelsOfProperty.{max u v + 1, max u v, v, 0} A
    (E.property w d)

/-- Each component projects from the full subgroupoid and then forgets the steps. -/
theorem forget_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((E.forget.{u,v} w d).app X).toFunctor =
      ((E.property w d).prop X).ι ⋙ Labelled.forget := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_app_toFunctor.{max u v + 1,
    max u v, v, 0} A (E.property w d) X

/-- The underlying module of the projection. -/
@[simp] theorem forget_app_obj (M : F X) :
    ((E.forget.{u,v} w d).app (O X)).toFunctor.obj M = M.obj.W := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_app_obj.{max u v + 1,
    max u v, v, 0} A (E.property w d) (X := O X) M

/-- On arrows the projection takes the forward map of the module isomorphism. -/
@[simp] theorem forget_app_map {M N : F X} (a : M ⟶ N) :
    ((E.forget.{u,v} w d).app (O X)).toFunctor.map a =
      eqToHom (E.forget_app_obj.{u,v} w d M) ≫ a.hom.iso.hom ≫
        eqToHom (E.forget_app_obj.{u,v} w d N).symm := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_app_map.{max u v + 1,
    max u v, v, 0} A (E.property w d) (X := O X) a

@[simp] theorem forget_naturality_hom_app (f : X ⟶ Y) (M : F Y) :
    ((E.forget.{u,v} w d).naturality f.op.toLoc).hom.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor, forget_app_toFunctor.{u,v},
          forget_app_toFunctor.{u,v}]
        rfl) := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_naturality_hom_app.{max u v + 1,
    max u v, v, 0} A (E.property w d) f.op.toLoc M

@[simp] theorem forget_naturality_inv_app (f : X ⟶ Y) (M : F Y) :
    ((E.forget.{u,v} w d).naturality f.op.toLoc).inv.toNatTrans.app M =
      eqToHom (by
        rw [Cat.Hom.comp_toFunctor, Cat.Hom.comp_toFunctor, forget_app_toFunctor.{u,v},
          forget_app_toFunctor.{u,v}]
        rfl) := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_naturality_inv_app.{max u v + 1,
    max u v, v, 0} A (E.property w d) f.op.toLoc M

instance (X : LocallyDiscrete Cᵒᵖ) : ((E.forget.{u,v} w d).app X).toFunctor.Faithful := by
  exact Pseudofunctor.MonoidFamily.faithful_forgetLabelsOfProperty_app.{max u v + 1,
    max u v, v, 0} A (E.property w d) X

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
