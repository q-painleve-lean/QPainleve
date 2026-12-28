/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Forget

/-! # Forgetting stability or the entire filtration -/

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

variable {A} [Fintype I] {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)
    [∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "F" => E.StableFibre w d
local notation "P" => E.stable w d

/-- The full inclusion retaining every step and forgetting the index conditions. -/
@[expose] def stableToOrdered : P ⟶ E.ordered w d :=
  (E.property w d).lift (E.stableProperty w d).ι
    (fun _ M ↦ M.property.toIsOrdered)

/-- At each vertex the component is inclusion into the ordered diagrams. -/
theorem stableToOrdered_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((E.stableToOrdered.{u,v} w d).app X).toFunctor =
      ObjectProperty.ιOfLE (show (E.stableProperty w d).prop X ≤
        (E.property w d).prop X from fun _ h ↦ h.toIsOrdered) := by rfl

/-- The inclusion retains exactly the labelled module. -/
@[simp] theorem stableToOrdered_app_obj {X : LocallyDiscrete Cᵒᵖ}
    (M : (E.stableProperty w d).Obj X) :
    (((E.stableToOrdered.{u,v} w d).app X).toFunctor.obj M).obj = M.obj := by rfl

/-- The inclusion leaves each labelled isomorphism unchanged. -/
@[simp] theorem stableToOrdered_app_map {X : LocallyDiscrete Cᵒᵖ}
    {M N : (E.stableProperty w d).Obj X} (a : M ⟶ N) :
    (((E.stableToOrdered.{u,v} w d).app X).toFunctor.map a).hom = a.hom := by rfl

/-- The strong transformation retaining the action but forgetting the filtration. -/
def stableForget : P ⟶ A.modules :=
  Pseudofunctor.MonoidFamily.forgetLabelsOfProperty.{max u v + 1, max u v, v, 0} A
    (E.stableProperty w d)

/-- Each component projects from the full subgroupoid and then forgets the steps. -/
theorem stableForget_app_toFunctor (X : LocallyDiscrete Cᵒᵖ) :
    ((E.stableForget.{u,v} w d).app X).toFunctor =
      ((E.stableProperty w d).prop X).ι ⋙ Labelled.forget := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_app_toFunctor.{max u v + 1,
    max u v, v, 0} A (E.stableProperty w d) X

/-- The underlying module of the projection. -/
@[simp] theorem stableForget_app_obj (M : F X) :
    ((E.stableForget.{u,v} w d).app (O X)).toFunctor.obj M = M.obj.W := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_app_obj.{max u v + 1,
    max u v, v, 0} A (E.stableProperty w d) (X := O X) M

/-- On arrows the projection takes the forward map of the module isomorphism. -/
@[simp] theorem stableForget_app_map {M N : F X} (a : M ⟶ N) :
    ((E.stableForget.{u,v} w d).app (O X)).toFunctor.map a =
      eqToHom (E.stableForget_app_obj.{u,v} w d M) ≫ a.hom.iso.hom ≫
        eqToHom (E.stableForget_app_obj.{u,v} w d N).symm := by
  exact Pseudofunctor.MonoidFamily.forgetLabelsOfProperty_app_map.{max u v + 1,
    max u v, v, 0} A (E.stableProperty w d) (X := O X) a

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
