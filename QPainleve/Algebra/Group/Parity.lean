/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Integer parity indicator on additive types
-/

public noncomputable section

namespace QPainleve.IntegralTorus

open Classical in
/-- The correction is supported on weights that are nonzero modulo two. -/
def parity {M : Type*} [Add M] (m : M) : ℤ := if Even m then 0 else 1

/-- Compute parity with any decision procedure for divisibility by two. -/
theorem parity_eq {M : Type*} [Add M] (m : M) [Decidable (Even m)] :
    parity m = if Even m then 0 else 1 := by unfold parity; split_ifs <;> rfl

@[simp] theorem parity_of_even {M : Type*} [Add M] {m : M} (hm : Even m) :
    parity m = 0 := by simp [parity, hm]

@[simp] theorem parity_of_not_even {M : Type*} [Add M] {m : M} (hm : ¬ Even m) :
    parity m = 1 := by simp [parity, hm]

/-- The parity vanishes exactly on doubles. -/
@[simp] theorem parity_eq_zero_iff {M : Type*} [Add M] (m : M) : parity m = 0 ↔ Even m := by
  by_cases hm : Even m <;> simp [hm]

/-- The parity is one exactly outside the doubles. -/
@[simp] theorem parity_eq_one_iff {M : Type*} [Add M] (m : M) : parity m = 1 ↔ ¬ Even m := by
  by_cases hm : Even m <;> simp [hm]

@[simp high] theorem parity_zero {M : Type*} [AddZeroClass M] : parity (0 : M) = 0 :=
  parity_of_even Even.zero

@[simp] theorem parity_map {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (m : M) :
    parity (e m) = parity m := by
  have he : Even (e m) ↔ Even m := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨e.symm x, by simpa using congrArg e.symm hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, map_add e x x⟩
  classical
  rw [parity_eq, parity_eq m, he]

@[simp] theorem parity_neg {M : Type*} [SubtractionMonoid M] (m : M) :
    parity (-m) = parity m := by
  classical
  rw [parity_eq, parity_eq m, even_neg]

end QPainleve.IntegralTorus
