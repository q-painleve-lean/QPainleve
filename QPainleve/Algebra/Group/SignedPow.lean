/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Nat.Cast.Defs

/-! # Signed powers of a pair of monoid elements -/

public section

namespace Int

variable {R : Type*} [Monoid R]

/-- A nonnegative index takes powers of the first element. A negative index
takes powers of the second, with no inverse or commutativity assumption. -/
def signedPow (x y : R) (i : ℤ) : R := x ^ i.toNat * y ^ (-i).toNat

/-- Evaluate at an arbitrary integer without choosing its sign. -/
theorem signedPow_def (x y : R) (i : ℤ) :
    signedPow x y i = x ^ i.toNat * y ^ (-i).toNat := by rfl

@[simp] theorem signedPow_zero (x y : R) : signedPow x y 0 = 1 := by
  simp [signedPow_def]

@[simp] theorem signedPow_natCast (x y : R) (n : ℕ) : signedPow x y n = x ^ n := by
  simp [signedPow_def]

@[simp] theorem signedPow_neg_natCast (x y : R) (n : ℕ) :
    signedPow x y (-(n : ℤ)) = y ^ n := by
  simp [signedPow_def]

@[simp] theorem signedPow_one (x y : R) : signedPow x y 1 = x := by
  simp [signedPow_def]

@[simp] theorem signedPow_neg_one (x y : R) : signedPow x y (-1) = y := by
  simp [signedPow_def]

@[simp] theorem signedPow_ofNat (x y : R) (n : ℕ) [n.AtLeastTwo] :
    signedPow x y (ofNat(n) : ℤ) = x ^ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := n), signedPow_natCast]

@[simp] theorem signedPow_neg_ofNat (x y : R) (n : ℕ) [n.AtLeastTwo] :
    signedPow x y (-ofNat(n) : ℤ) = y ^ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := n), signedPow_neg_natCast]

@[simp] theorem signedPow_negSucc (x y : R) (n : ℕ) :
    signedPow x y (Int.negSucc n) = y ^ (n + 1) := by
  exact signedPow_neg_natCast x y (n + 1)

@[simp] theorem _root_.map_signedPow {S F : Type*} [Monoid S] [FunLike F R S]
    [MonoidHomClass F R S] (φ : F) (x y : R) (i : ℤ) :
    φ (signedPow x y i) = signedPow (φ x) (φ y) i := by
  rw [signedPow_def, map_mul, map_pow, map_pow, signedPow_def]

/-- Prepending the first element creates a mixed product only at negative indices. -/
theorem mul_signedPow_left (x y : R) (i : ℤ) :
    x * signedPow x y i = (if i < 0 then x * y else 1) * signedPow x y (i + 1) := by
  rw [signedPow_def, signedPow_def]
  by_cases h : i < 0
  · rw [ite_eq_left h, show i.toNat = 0 by omega, show (i + 1).toNat = 0 by omega,
      show (-i).toNat = (-(i + 1)).toNat + 1 by omega, pow_succ']
    simp [mul_assoc]
  · rw [ite_eq_right h, show (-i).toNat = 0 by omega, show (-(i + 1)).toNat = 0 by omega,
      show (i + 1).toNat = i.toNat + 1 by omega, pow_succ']
    simp

/-- Negating the index exchanges the two elements. -/
theorem signedPow_neg (x y : R) (i : ℤ) : signedPow x y (-i) = signedPow y x i := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i <;> simp

/-- Prepending the second element creates a mixed product only at positive indices. -/
theorem mul_signedPow_right (x y : R) (i : ℤ) :
    y * signedPow x y i = (if 0 < i then y * x else 1) * signedPow x y (i - 1) := by
  simpa only [signedPow_neg, Int.neg_lt_zero_iff, show -i + 1 = -(i - 1) by omega] using
    mul_signedPow_left y x (-i)

end Int
