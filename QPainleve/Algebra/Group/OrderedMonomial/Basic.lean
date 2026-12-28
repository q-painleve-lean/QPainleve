/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.Commute
import TauCeti.Data.Int.MulPred
import TauCeti.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring

/-! # Ordered monomials with a central commutation factor -/

public section

open scoped commutatorElement

namespace Commute

variable {G : Type*} [Group G] {p z F : G}
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)

include hz hf h

/-- Multiply two ordered monomials, keeping the central power on the left. -/
theorem ordered_mul (i j k l : ℤ) :
    z ^ i * F ^ j * (z ^ k * F ^ l) = p ^ (j * k) * (z ^ (i + k) * F ^ (j + l)) := by
  rw [← mul_assoc, mul_assoc (z ^ i), hz.zpow_mul_zpow_of_mul_eq hf h,
    ← mul_assoc, ← mul_assoc, (hz.zpow_zpow _ _).symm.eq, zpow_add, zpow_add]
  simp only [mul_assoc]

/-- The factor on exchanging ordered monomials is determined by their
signed determinant. -/
theorem ordered_comm (i j k l : ℤ) :
    z ^ i * F ^ j * (z ^ k * F ^ l) =
      p ^ (j * k - l * i) * (z ^ k * F ^ l * (z ^ i * F ^ j)) := by
  rw [hz.ordered_mul hf h, hz.ordered_mul hf h, ← mul_assoc (p ^ (_ - _)),
    ← zpow_add, sub_add_cancel,
    add_comm i k, add_comm j l]

/-- The central-commutator power formula for every integer, including
negative powers of the product. -/
theorem mul_zpow_of_mul_eq (n : ℤ) :
    (z * F) ^ n = p ^ (n * (n - 1) / 2) * (z ^ n * F ^ n) := by
  have hc : ⁅F, z⁆ = p := by
    rw [commutatorElement_def, h, mul_inv_cancel_right, mul_inv_cancel_right]
  have pos (d : ℕ) :
      (z * F) ^ (d : ℤ) = p ^ ((d : ℤ) * (d - 1) / 2) * (z ^ (d : ℤ) * F ^ (d : ℤ)) := by
    have e := Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
      (a := z) (b := F) (by rw [hc]; exact hz.symm) (by rw [hc]; exact hf.symm) d
    rw [← Int.natCast_choose_two, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      e, hc, ((hz.pow_pow _ _).mul_right (hf.pow_pow _ _)).eq]
  rcases Int.eq_nat_or_neg n with ⟨d, rfl | rfl⟩
  · exact pos d
  rw [zpow_neg, pos, mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg,
    hz.zpow_mul_zpow_of_mul_eq hf h, mul_assoc (p ^ _), mul_assoc (p ^ _),
    (((hz.zpow_zpow _ _).mul_right (hf.zpow_zpow _ _)).inv_left).symm.eq,
    ← zpow_neg, ← mul_assoc (p ^ _), ← zpow_add]
  congr 2
  rw [show -(d : ℤ) * (-(d : ℤ) - 1) = d * ((d : ℤ) + 1) by ring, neg_mul_neg, ← sq,
    ← Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two]
  ring

/-- Collect all factors of an integer power of an ordered monomial. -/
theorem ordered_zpow (i j n : ℤ) :
    (z ^ i * F ^ j) ^ n =
      p ^ (j * i * (n * (n - 1) / 2)) * (z ^ (i * n) * F ^ (j * n)) := by
  rw [(hz.zpow_zpow (j * i) i).mul_zpow_of_mul_eq (hf.zpow_zpow _ j)
    (hz.zpow_mul_zpow_of_mul_eq hf h j i), ← zpow_mul, ← zpow_mul, ← zpow_mul]

/-- Collect a product of two powered monomials. The first two terms in
the exponent come from the separate powers and the last from reordering. -/
theorem ordered_zpow_mul (i j k l r s : ℤ) :
    (z ^ i * F ^ j) ^ r * (z ^ k * F ^ l) ^ s =
      p ^ (j * i * (r * (r - 1) / 2) + l * k * (s * (s - 1) / 2) + j * r * (k * s)) *
        (z ^ (i * r + k * s) * F ^ (j * r + l * s)) := by
  rw [hz.ordered_zpow hf h, hz.ordered_zpow hf h,
    ((hz.zpow_zpow _ _).mul_right (hf.zpow_zpow _ _)).symm.mul_mul_mul_comm,
    hz.ordered_mul hf h, ← mul_assoc, ← zpow_add, ← zpow_add]

end Commute
