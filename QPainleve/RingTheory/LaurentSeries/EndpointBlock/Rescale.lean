/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
import TauCeti.RingTheory.LaurentSeries.Rescale
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.HahnSeries.Addition

/-!
# Rescaling endpoint coordinates

A change of units on z and y induces a diagonal change on the residue
basis followed by rescaling of the Laurent variable. The map goes from
the new coordinates to the old ones.
-/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {G : Type*} [CommGroup G] {m : ℕ} {a ℓ n : ℤ}

section Weights

variable (α η : G) (h : (m : ℤ) * ℓ + a * n = 1)

include h in
/-- The multiplier of u respects the equation relating its m-th power to z. -/
theorem parameter_mul_pow :
    (α ^ ℓ * η ^ n) ^ (m : ℤ) = α * (α ^ (-a) * η ^ (m : ℤ)) ^ n := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← mul_assoc, mul_comm n]
  congr 1
  rw [show ℓ * (m : ℤ) = 1 + -a * n by linear_combination h, zpow_add, zpow_one]

include h in
/-- The local expression for y has multiplier η. -/
theorem parameter_mul_weight :
    (α ^ (-a) * η ^ (m : ℤ)) ^ ℓ * (α ^ ℓ * η ^ n) ^ a = η := by
  rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_mul, ← zpow_add, ← zpow_add, mul_comm n, h, neg_mul, mul_comm ℓ,
    neg_add_cancel, zpow_zero, one_mul, zpow_one]

end Weights

variable {R : Type*} [CommSemiring R] (α γ : Rˣ)

/-- Pull back along z' = α z and u' = γ u on the m residue coordinates. -/
def residueRescale (m : ℕ) : (ZMod m → R⸨X⸩) ≃ₗ[R] (ZMod m → R⸨X⸩) :=
  LinearEquiv.piCongrRight fun i ↦
    (rescale α).toLinearEquiv.trans (LinearEquiv.smulOfUnit (γ ^ i.val))

@[simp] theorem residueRescale_apply (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    residueRescale α γ m x i = (↑(γ ^ i.val) : R) • rescale α (x i) := by
  rfl

/-- Each coefficient is multiplied by a unit with the two coordinate weights. -/
theorem coeff_residueRescale (x : ZMod m → R⸨X⸩) (i : ZMod m) (k : ℤ) :
    (residueRescale α γ m x i).coeff k =
      (↑(γ ^ i.val * α ^ k) : R) * (x i).coeff k := by
  simp [mul_assoc]

@[simp↓] theorem support_residueRescale (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    (residueRescale α γ m x i).support = (x i).support := by
  ext k
  rw [mem_support, coeff_residueRescale, mem_support, ne_eq, Units.mul_right_eq_zero]

theorem residueRescale_trans (β δ : Rˣ) :
    (residueRescale α γ m).trans (residueRescale β δ m) =
      residueRescale (β * α) (δ * γ) m := by
  ext x i k
  simp only [LinearEquiv.trans_apply, coeff_residueRescale, mul_pow, mul_zpow, Units.val_mul]
  ac_rfl

@[simp] theorem residueRescale_one :
    residueRescale (1 : Rˣ) 1 m = LinearEquiv.refl R _ := by
  ext x i k
  simp

/-- Scalar multiplication is transported by substitution in the Laurent variable. -/
theorem residueRescale_smul (t : R⸨X⸩) (x : ZMod m → R⸨X⸩) :
    residueRescale α γ m (t • x) = rescale α t • residueRescale α γ m x := by
  funext i
  simp [mul_smul_comm]

section Block

variable [NeZero m] {δ : Rˣ} (hc : γ ^ (m : ℤ) = α * δ ^ n)
  (τ : Rˣ)

include hc in
private theorem residue_weight (s : ℤ) :
    γ ^ (s : ZMod m).val * α ^ (s / m) * δ ^ (n * (s / m)) = γ ^ s := by
  rw [mul_assoc, zpow_mul, ← mul_zpow, ← hc, ← zpow_mul, ← zpow_natCast,
    ZMod.val_intCast, ← zpow_add, Int.emod_add_mul_ediv]

include hc in
/-- Each ramified monomial pulls back with its signed power of the unit γ. -/
theorem residueRescale_monomial (s : ℤ) :
    residueRescale α γ m (monomial m (δ * τ) n s) =
      (↑(γ ^ s) : R) • monomial m τ n s := by
  funext i
  by_cases e : i = (s : ZMod m)
  · subst i
    simp only [residueRescale_apply, monomial_def, Pi.single_eq_same, rescale_single,
      Pi.smul_apply, ← TauCeti.hahnSeries_single_smul, smul_eq_mul, mul_zpow, Units.val_mul]
    rw [← residue_weight α γ hc s]
    simp only [Units.val_mul, mul_assoc]
  · simp [monomial_def, e]

include hc in
/-- Rescaling intertwines the two Frobenius maps up to the multiplier of y. -/
theorem residueRescale_frobenius (p : Rˣ) (a ℓ : ℤ) (x : ZMod m → R⸨X⸩) :
    residueRescale α γ m (frobenius m p (δ * τ) a ℓ n x) =
      (↑(δ ^ ℓ * γ ^ a) : R) • frobenius m p τ a ℓ n (residueRescale α γ m x) := by
  funext j
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective j
  rw [Equiv.coe_addRight]
  have hw := residue_weight α γ hc (a + i.val)
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, add_comm _ i, zpow_add,
    zpow_natCast] at hw
  ext k
  simp only [coeff_residueRescale, frobenius_apply_add, coeff_single_mul, coeff_rescale,
    Pi.smul_apply, coeff_smul, smul_eq_mul, weight_apply]
  rw [show α ^ k = α ^ ((a + i.val) / m) * α ^ (k - (a + i.val) / m) by
    rw [← zpow_add, add_sub_cancel], mul_zpow, zpow_add δ]
  simp only [Units.val_mul]
  have he := congrArg Units.val hw
  simp only [Units.val_mul] at he
  let r := (a + i.val) / (m : ℤ)
  convert congrArg (fun t ↦ t * (↑(α ^ (k - r)) * ↑(δ ^ ℓ) * ↑(τ ^ (ℓ + n * r)) *
    ↑(p ^ (k - r)) * (x i).coeff (k - r))) he using 1 <;> unfold r <;> ring

end Block

/-- Under z' = α z and y' = η y the center and ramified parameter
scale by their character values, and Frobenius picks up exactly η. -/
theorem coordinate_change_frobenius [NeZero m] (η p τ : Rˣ)
    (h : (m : ℤ) * ℓ + a * n = 1) (x : ZMod m → R⸨X⸩) :
    residueRescale α (α ^ ℓ * η ^ n) m
        (frobenius m p (α ^ (-a) * η ^ (m : ℤ) * τ) a ℓ n x) =
      (η : R) • frobenius m p τ a ℓ n (residueRescale α (α ^ ℓ * η ^ n) m x) := by
  rw [residueRescale_frobenius _ _ (parameter_mul_pow α η h), parameter_mul_weight α η h]

/-- For either end, z = x^ε and τ = t^ε, where ε is the sign of b.
Scaling x by ρ scales the original center by ρ^(-a) η^b. -/
theorem signed_coordinate_change_frobenius [NeZero m] (ρ η p t : Rˣ)
    {ε b : ℤ} (he : ε * b = m) (h : (m : ℤ) * ℓ + a * n = 1)
    (x : ZMod m → R⸨X⸩) :
    residueRescale (ρ ^ ε) (ρ ^ (ε * ℓ) * η ^ n) m
        (frobenius m p ((ρ ^ (-a) * η ^ b * t) ^ ε) a ℓ n x) =
      (η : R) • frobenius m p (t ^ ε) a ℓ n
        (residueRescale (ρ ^ ε) (ρ ^ (ε * ℓ) * η ^ n) m x) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b, he, mul_comm (-a),
    zpow_mul ρ ε, zpow_mul ρ ε]
  exact coordinate_change_frobenius _ _ _ _ h x

/-- Shearing y by z^k adjusts the Bézout coefficient of m and fixes n. -/
theorem shear_bezout (h : (m : ℤ) * ℓ + a * n = 1) (k : ℤ) :
    (m : ℤ) * (ℓ - k * n) + (a + k * m) * n = 1 := by
  linear_combination h

/-- The ramified parameter is unchanged by a shear. The extra turns are
exactly multiplication by z^k, including negative k. -/
theorem shear_frobenius [NeZero m] (p τ : Rˣ) (a ℓ n k : ℤ) (x : ZMod m → R⸨X⸩) :
    frobenius m p τ (a + k * m) (ℓ - k * n) n x =
      (unitX ^ k : R⸨X⸩ˣ) • frobenius m p τ a ℓ n x := by
  have he : ((a + k * m : ℤ) : ZMod m) = (a : ZMod m) := by simp
  funext j
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective j
  rw [Equiv.coe_addRight, Pi.smul_apply, frobenius_apply_add]
  conv_lhs => rw [← he, frobenius_apply_add]
  have hd : (a + k * m + i.val) / (m : ℤ) = (a + i.val) / m + k := by
    rw [add_right_comm, Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne m)]
  rw [weight_apply, weight_apply, hd, show ℓ - k * n + n * ((a + i.val) / (m : ℤ) + k) =
    ℓ + n * ((a + i.val) / (m : ℤ)) by ring, Units.smul_def, val_unitX_zpow,
    smul_eq_mul, ← mul_assoc, single_mul_single, one_mul, add_comm k]

end QPainleve.EndpointBlock
