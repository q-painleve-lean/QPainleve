/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Linear.CompositionPairing
public import Mathlib.CategoryTheory.Shift.Basic

/-! # The object property on which a trace pairing gives duality -/

public section

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  {k : Type*} [CommSemiring k] [Linear k C]
  {E : Type*} [AddCommMonoid E] [Module k E] {P Q : C}
  (τ : (P ⟶ Q) →ₗ[k] E)

/-- The trace identifies maps from each shift of the object to `Q`
with the `E`-valued dual of maps to that shift from `P`. -/
def hasTraceDuality : ObjectProperty C :=
  fun X ↦ ∀ n : ℤ, Function.Bijective (compPairing τ (X⟦n⟧))

theorem hasTraceDuality_iff (X : C) :
    hasTraceDuality τ X ↔ ∀ n : ℤ, Function.Bijective (compPairing τ (X⟦n⟧)) := Iff.rfl

end CategoryTheory.Linear
