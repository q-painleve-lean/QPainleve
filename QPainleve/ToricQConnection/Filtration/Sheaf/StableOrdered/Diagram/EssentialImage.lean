/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Projection

/-! # The stable essential image inside the ordered problem -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*}
    {n : I → ℕ} (E : OrderedDiagram A n D)
variable [Fintype I] (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)
    [hA : ∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "η" => E.stableToOrdered w d

/-- All labelled isomorphisms between stable objects lift uniquely. -/
def fullyFaithfulStableToOrdered (Y : C) :
    ((η).app ⟨op Y⟩).toFunctor.FullyFaithful :=
  Pseudofunctor.ObjectProperty.fullyFaithfulιOfLE
    (P := E.stableProperty w d) (Q := E.property w d)
      (E.stableProperty_le_property w d) ⟨op Y⟩

/-- Membership in the essential image is intrinsic, including for objects
presented by isomorphic labelled diagrams. -/
@[simp↓] theorem stableToOrdered_essImage_iff (Y : C) (M : E.Fibre w d Y) :
    (η).essImageObjectProperty.prop ⟨op Y⟩ M ↔
      (E.stableProperty w d).prop ⟨op Y⟩ M.obj := by
  refine (Pseudofunctor.ObjectProperty.ιOfLE_essImage_iff
    (P := E.stableProperty w d) (Q := E.property w d)
      (E.stableProperty_le_property w d) ⟨op Y⟩ M).trans ?_
  exact Iff.rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.OrderedDiagram
