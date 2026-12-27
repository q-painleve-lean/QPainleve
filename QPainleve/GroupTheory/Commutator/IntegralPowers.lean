/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.GroupTheory.Commutator.Basic
public import TauCeti.Data.Int.MulPred

/-!
# Integral powers with a central commutator

The class-two binomial identity holds for all integer powers. The inverse case
requires interchanging the two entries as well as inverting them. Its exponent
is the triangular number `n (n - 1) / 2` even for negative `n`.
-/

public section

open scoped commutatorElement

variable {G : Type*} [Group G] {a b : G}

/-- A prescribed commutator is equivalent to the corresponding twisted product rule. -/
theorem commutatorElement_eq_iff_mul_eq {c : G} :
    ⁅a, b⁆ = c ↔ a * b = c * b * a := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]

namespace Commute

/-- If the commutator commutes with the right entry, its dependence on that entry
is multiplicative along all integer powers of the entry. -/
theorem commutatorElement_zpow_right (ha : Commute a ⁅b, a⁆) (k : ℤ) :
    ⁅b, a ^ k⁆ = ⁅b, a⁆ ^ k := by
  apply mul_right_cancel (b := a ^ k)
  rw [← conj_eq_commutatorElement_mul, map_zpow, conj_eq_commutatorElement_mul,
    ha.symm.mul_zpow]

/-- The left commutator obeys the corresponding power law for signed exponents. -/
theorem commutatorElement_zpow_left (hb : Commute b ⁅b, a⁆) (k : ℤ) :
    ⁅b ^ k, a⁆ = ⁅b, a⁆ ^ k := by
  have hc : Commute b ⁅a, b⁆ := commutatorElement_inv b a ▸ hb.inv_right
  rw [← commutatorElement_inv, hc.commutatorElement_zpow_right, ← inv_zpow,
    commutatorElement_inv]

/-- Class-two binomial expansion with signed exponents. The assumptions only
involve the commutator of the given pair. -/
theorem mul_zpow_eq_zpow_mul_zpow_mul_commutatorElement_zpow {a b : G}
    (ha : Commute a ⁅b, a⁆) (hb : Commute b ⁅b, a⁆) (k : ℤ) :
    (a * b) ^ k = a ^ k * b ^ k * ⁅b, a⁆ ^ (k * (k - 1) / 2) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [← Int.natCast_choose_two, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      ha.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hb]
  · have hswap : (b ^ n)⁻¹ * (a ^ n)⁻¹ =
        (a ^ n)⁻¹ * (b ^ n)⁻¹ * ⁅b, a⁆ ^ (n * n) := by
      have hb' : Commute b ⁅a, b⁆ := commutatorElement_inv b a ▸ hb.inv_right
      have ha' : Commute a ⁅a, b⁆ := commutatorElement_inv b a ▸ ha.inv_right
      have he := congrArg Inv.inv
        (hb'.inv_pow_mul_pow_mul_pow_eq_commutatorElement_pow_mul_pow ha' n n)
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_rev, ← inv_pow ⁅a, b⁆, commutatorElement_inv,
        ← mul_assoc] at he
      rw [mul_assoc, ((hb.pow_left n).inv_left.pow_right (n * n)).eq, ← mul_assoc,
        ← he, mul_inv_cancel_right]
    have hex : -(n : ℤ) * (-n - 1) / 2 = n * ((n : ℤ) + 1) / 2 := by
      rw [show -(n : ℤ) - 1 = -(n + 1) by omega, neg_mul_neg]
    rw [hex, Int.mul_add_one_ediv_two_eq, ← Int.natCast_choose_two, zpow_neg, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, zpow_natCast,
      ha.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hb, mul_inv_rev, mul_inv_rev,
      hswap, ← mul_assoc, ((ha.pow_left n).inv_left.mul_left (hb.pow_left n).inv_left).symm.pow_left
        (n.choose 2) |>.inv_left |>.eq, mul_assoc]
    rw [← zpow_natCast ⁅b, a⁆, ← zpow_neg, ← zpow_natCast ⁅b, a⁆, ← zpow_add, Int.natCast_mul]
    congr 2
    rw [← sq, ← Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two,
      ← Int.natCast_choose_two, ← add_assoc, neg_add_cancel_comm,
      Int.mul_add_one_ediv_two_eq, ← Int.natCast_choose_two]

end Commute
