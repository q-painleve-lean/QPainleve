/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Inclusion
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

/-- The stronger fibre condition implies the weaker one. -/
theorem stableProperty_le_property (X : LocallyDiscrete Cᵒᵖ) :
    (E.stableProperty w d).prop X ≤ (E.property w d).prop X :=
  fun _ h ↦ h.toIsOrdered

variable [∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

/-- The full inclusion retaining every step and forgetting the index conditions. -/
abbrev stableToOrdered : E.stable w d ⟶ E.ordered w d :=
  Pseudofunctor.ObjectProperty.ιOfLE (P := E.stableProperty w d) (Q := E.property w d)
    (E.stableProperty_le_property w d)

/-- At each vertex this is the component of `StableOrdered.forget`. -/
theorem stableToOrdered_app_toFunctor (X : C) :
    ((E.stableToOrdered w d).app ⟨op X⟩).toFunctor =
      StableOrdered.forget (A := (algebraAt A X).X) (j := E.j X) (w := w)
        (b := E.sectionMap X) (t := E.eigenvalue X) (d := d) :=
  Pseudofunctor.ObjectProperty.ιOfLE_app_toFunctor
    (P := E.stableProperty w d) (Q := E.property w d) (E.stableProperty_le_property w d) _

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
