/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.FactorThru

/-! # Subobjects determined by factorization -/

public section

namespace CategoryTheory.Subobject

/-- Two subobjects agree if precisely the same arrows factor through them. -/
theorem eq_of_factors_iff {C : Type*} [Category* C] {Y : C} {P Q : Subobject Y}
    (h : ∀ {T : C} (g : T ⟶ Y), P.Factors g ↔ Q.Factors g) : P = Q :=
  le_antisymm (le_of_factors ((h _).mp (factors_self _)))
    (le_of_factors ((h _).mpr (factors_self _)))

end CategoryTheory.Subobject
