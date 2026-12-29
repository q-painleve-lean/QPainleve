/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Forget

/-! # Forgetting stability

For the underlying module projection use
`A.forgetLabelsOfProperty (E.stableProperty w d)`.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*}

namespace OrderedDiagram

variable {A} [Fintype I] {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)
    [∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "P" => E.stable w d

/-- The full inclusion retaining every step and forgetting the index conditions. -/
def stableToOrdered : P ⟶ E.ordered w d :=
  (E.property w d).lift (E.stableProperty w d).ι
    (fun _ M ↦ M.property.toIsOrdered)

/-- At each vertex this is the component of `StableOrdered.forget`. -/
theorem stableToOrdered_app_toFunctor (X : C) :
    ((E.stableToOrdered w d).app ⟨op X⟩).toFunctor =
      StableOrdered.forget (A := (algebraAt A X).X) (j := E.j X) (w := w)
        (b := E.sectionMap X) (t := E.eigenvalue X) (d := d) := by rfl

/-- The inclusion retains exactly the labelled module. -/
@[simp] theorem stableToOrdered_app_obj {X : LocallyDiscrete Cᵒᵖ}
    (M : (E.stableProperty w d).Obj X) :
    (((E.stableToOrdered w d).app X).toFunctor.obj M).obj = M.obj := by rfl

/-- The inclusion leaves each labelled isomorphism unchanged. -/
@[simp] theorem stableToOrdered_app_map {X : LocallyDiscrete Cᵒᵖ}
    {M N : (E.stableProperty w d).Obj X} (a : M ⟶ N) :
    (((E.stableToOrdered w d).app X).toFunctor.map a).hom =
      eqToHom (E.stableToOrdered_app_obj w d M) ≫ a.hom ≫
        eqToHom (E.stableToOrdered_app_obj w d N).symm := by
  change a.hom = 𝟙 _ ≫ a.hom ≫ 𝟙 _
  simp

/-- Forgetting stability commutes with reindexing by the canonical identification. -/
@[simp] theorem stableToOrdered_naturality_hom_app {X Y : LocallyDiscrete Cᵒᵖ}
    (f : X ⟶ Y) (M : (E.stableProperty w d).Obj X) :
    ((E.stableToOrdered w d).naturality f).hom.toNatTrans.app M = eqToHom (by rfl) := by rfl

/-- The inverse comparison also acts by the canonical identification. -/
@[simp] theorem stableToOrdered_naturality_inv_app {X Y : LocallyDiscrete Cᵒᵖ}
    (f : X ⟶ Y) (M : (E.stableProperty w d).Obj X) :
    ((E.stableToOrdered w d).naturality f).inv.toNatTrans.app M = eqToHom (by rfl) := by rfl

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
