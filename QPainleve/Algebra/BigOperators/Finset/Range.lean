/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted sums over a range
-/

public section

namespace Finset

/-- Twice a first moment splits into a multiple of the total mass and the sum of
all signed pairwise differences. -/
theorem two_mul_sum_range_mul_eq_add_sum_range_sub {R : Type*} [CommRing R]
    (r : ℕ) (s : ℕ → R) :
    2 * ∑ i ∈ range r, (i : R) * s i =
    (r - 1 : R) * ∑ i ∈ range r, s i +
      ∑ i ∈ range r, ∑ j ∈ range i, (s i - s j) := by
  rw [sum_range_sum_range_sub_eq_sum_range_mul, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

end Finset
