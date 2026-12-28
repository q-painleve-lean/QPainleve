/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Weighted lengths of integer intervals -/

public section

namespace Finset

variable {I : Type*} [Fintype I]

/-- Moving from the upper endpoints to the lower ones increases the
index by the sum of the interval lengths with their given weights. -/
theorem interval_index (d : I → ℕ) {l c : I → ℤ} (h : l ≤ c) (e : ℤ) :
    e - (∑ i, c i * (d i : ℤ)) + ↑(∑ i, (c i - l i).toNat * d i) =
      e - ∑ i, l i * (d i : ℤ) := by
  suffices (∑ i, c i * (d i : ℤ)) - ↑(∑ i, (c i - l i).toNat * d i) =
      ∑ i, l i * (d i : ℤ) by omega
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Nat.cast_mul, Int.toNat_of_nonneg (sub_nonneg.mpr (h i)), sub_mul, sub_sub_cancel]

end Finset
