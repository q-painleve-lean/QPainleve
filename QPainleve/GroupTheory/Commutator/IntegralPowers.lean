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

namespace Commute

/-- If the commutator commutes with the right entry, its dependence on that entry
is multiplicative along all integer powers of the entry. -/
theorem commutatorElement_zpow_right (ha : Commute a ⁅b, a⁆) (k : ℤ) :
    ⁅b, a ^ k⁆ = ⁅b, a⁆ ^ k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast, ha.commutatorElement_pow_right]
  · have he : ⁅b, a⁻¹⁆ = ⁅b, a⁆⁻¹ := by
      rw [commutatorElement_inv_right, ← commutatorElement_inv, ha.inv_right.inv_left.eq,
        inv_mul_cancel_right]
    have hc : Commute a⁻¹ ⁅b, a⁻¹⁆ := he.symm ▸ ha.inv_inv
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
      ← hc.commutatorElement_pow_right, he, inv_pow]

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
      have hb' : Commute b ⁅b, a ^ (-(n : ℤ))⁆ := by
        rw [ha.commutatorElement_zpow_right]
        exact hb.zpow_right _
      have hcomm : ⁅(b ^ n)⁻¹, (a ^ n)⁻¹⁆ = ⁅b, a⁆ ^ (n * n) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
          hb'.commutatorElement_zpow_left, ha.commutatorElement_zpow_right, ← zpow_mul,
          neg_mul_neg, ← Int.natCast_mul, zpow_natCast]
      have hc : Commute ((a ^ n)⁻¹ * (b ^ n)⁻¹) ⁅(b ^ n)⁻¹, (a ^ n)⁻¹⁆ := by
        rw [hcomm]
        exact (ha.pow_left n).inv_left.mul_left (hb.pow_left n).inv_left |>.pow_right _
      rw [← hcomm, hc.eq, commutatorElement_def]
      group
    have hex : -(n : ℤ) * (-n - 1) / 2 = n * ((n : ℤ) + 1) / 2 := by
      rw [show -(n : ℤ) - 1 = -(n + 1) by omega, neg_mul_neg]
    rw [hex, Int.mul_add_one_ediv_two_eq, ← Int.natCast_choose_two, zpow_neg, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, zpow_natCast,
      ha.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hb, mul_inv_rev, mul_inv_rev,
      hswap, ← mul_assoc, ((ha.pow_left n).inv_left.mul_left (hb.pow_left n).inv_left).symm.pow_left
        (n.choose 2) |>.inv_left |>.eq, mul_assoc]
    rw [← zpow_natCast ⁅b, a⁆, ← zpow_neg, ← zpow_natCast ⁅b, a⁆, ← zpow_add, Int.natCast_mul]
    congr 2
    have hc := Int.two_mul_mul_sub_one_ediv_two n
    rw [← Int.natCast_choose_two, mul_sub, mul_one] at hc
    omega

end Commute
