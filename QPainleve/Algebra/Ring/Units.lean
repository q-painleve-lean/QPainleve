/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Ring.Basic

/-!
# Differences of integral powers of a unit
-/

public section

variable {R : Type*}

/-- Inverting all positive differences from one separates any two ordered integral
powers, including negative degrees. -/
theorem Units.isUnit_zpow_sub_zpow_of_lt [Ring R] {q : Rˣ}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (j i : ℤ) (hij : i < j) :
    IsUnit ((↑(q ^ j) : R) - ↑(q ^ i)) := by
  have h := (hq (j - i).toNat (by omega)).mul (q ^ i).isUnit
  rw [sub_mul, one_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    Int.toNat_of_nonneg (by omega : 0 ≤ j - i), ← zpow_add, show j - i + i = j by omega] at h
  exact h
