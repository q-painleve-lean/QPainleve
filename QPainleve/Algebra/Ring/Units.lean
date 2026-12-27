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

/-- Distinct sites of a unit-scaled geometric progression are separated
when all positive powers are separated from one. -/
theorem Units.isUnit_zpow_mul_sub_zpow_mul_of_lt [Ring R] {q : Rˣ}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (t : Rˣ) (j i : ℤ) (hij : i < j) :
    IsUnit ((↑(q ^ j * t) : R) - ↑(q ^ i * t)) := by
  rw [Units.val_mul, Units.val_mul, ← sub_mul]
  exact (Units.isUnit_zpow_sub_zpow_of_lt hq j i hij).mul t.isUnit

/-- Translating two separated orbits by independent powers preserves separation. -/
theorem Units.isUnit_sub_of_orbit_separation [Ring R] {q : Rˣ} {x y : R}
    (hs : ∀ k : ℤ, IsUnit (x - (↑(q ^ k) : R) * y)) (m n : ℤ) :
    IsUnit ((↑(q ^ m) : R) * x - (↑(q ^ n) : R) * y) := by
  have hh := (q ^ m).isUnit.mul (hs (n - m))
  rwa [mul_sub, ← mul_assoc, ← Units.val_mul, ← zpow_add, show m + (n - m) = n by omega] at hh

/-- A unit difference of ratios becomes a unit difference of the corresponding translates
after multiplication by the common invertible factor. -/
theorem Units.isUnit_mul_zpow_sub_mul_zpow {S : Type*} [CommRing S]
    {x y q : Sˣ} {m n : ℤ}
    (h : IsUnit ((↑(x / y) : S) - ↑(q ^ (n - m) : Sˣ))) :
    IsUnit ((↑(x * q ^ m) : S) - ↑(y * q ^ n)) := by
  have he := h.mul (y * q ^ m).isUnit
  rw [sub_mul, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, div_mul_cancel,
    mul_left_comm (q ^ (n - m)), ← zpow_add, Int.sub_add_cancel] at he
  exact he
