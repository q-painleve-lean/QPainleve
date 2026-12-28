/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.OrderedMonomial.Bezout
import TauCeti.Data.Int.MulPred
import Mathlib.Tactic.LinearCombination

/-!
# Normalization of the degree-zero operator

The exponent used to read the boundary character is integral for a
primitive ray. The normalized operator is unchanged by a shear of the
complementary coordinate, including for negative shifts.
-/

public section

namespace MonomialFiber

/-- Primitivity makes the half-product an exact integer. -/
theorem two_mul_turn_exponent {m a u v : ℤ} (hb : m * u + a * v = 1) :
    2 * ((a - 1) * (m - 1) / 2) = (a - 1) * (m - 1) := by
  have he : (a - 1) * (m - 1) = ((a - 1) * u * (m * (m - 1) / 2) +
      (m - 1) * v * (a * (a - 1) / 2)) * 2 := by
    linear_combination -(a - 1) * (m - 1) * hb -
      (a - 1) * u * Int.two_mul_mul_sub_one_ediv_two m -
      (m - 1) * v * Int.two_mul_mul_sub_one_ediv_two a
  rw [he, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0), mul_comm]

/-- A shear adds the triangular number times the shear coefficient. -/
theorem turn_exponent_shear (m a k : ℤ) :
    (a + k * m - 1) * (m - 1) / 2 =
      (a - 1) * (m - 1) / 2 + k * (m * (m - 1) / 2) := by
  have he : (a + k * m - 1) * (m - 1) =
      (a - 1) * (m - 1) + k * (m * (m - 1) / 2) * 2 := by
    linear_combination -k * Int.two_mul_mul_sub_one_ediv_two m
  rw [he, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]

/-- The factor on the turn cancels the change of its normalizing exponent. -/
theorem normalized_turn_shear {H : Type*} [Group H] {p z F : H}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F) (m a k : ℤ) :
    p ^ (-((a + k * m - 1) * (m - 1) / 2)) *
        (z ^ (-(a + k * m)) * (z ^ k * F) ^ m) =
      p ^ (-((a - 1) * (m - 1) / 2)) * (z ^ (-a) * F ^ m) := by
  rw [neg_add, ← sub_eq_add_neg, ordered_shear hz hf h, ← mul_assoc, ← zpow_add,
    turn_exponent_shear, neg_add, add_assoc, neg_add_cancel, add_zero]

end MonomialFiber
