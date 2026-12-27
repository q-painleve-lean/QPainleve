/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
import TauCeti.RingTheory.LaurentSeries.Rescale
import QPainleve.Algebra.Group.MonomialFiber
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

variable {m : ℕ} {a ℓ n : ℤ}
variable {R : Type*} [CommSemiring R] (α γ : Rˣ)

/-- Pull back along z' = α z and u' = γ u on the m residue coordinates. -/
def residueRescale (m : ℕ) : (ZMod m → R⸨X⸩) ≃ₗ[R] (ZMod m → R⸨X⸩) :=
  (Equiv.refl (ZMod m)).monomialRescaleEquiv (fun _ ↦ 0) (fun i ↦ γ ^ i.val) (fun _ ↦ α)

@[simp] theorem residueRescale_apply (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    residueRescale α γ m x i = (↑(γ ^ i.val) : R) • rescale α (x i) := by
  simpa only [residueRescale, Equiv.refl_apply, single_zero_mul_eq_smul] using
    (Equiv.refl (ZMod m)).monomialRescaleEquiv_apply_apply (fun _ ↦ 0)
      (fun j ↦ γ ^ j.val) (fun _ ↦ α) x i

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

@[simp] theorem residueRescale_symm :
    (residueRescale α γ m).symm = residueRescale α⁻¹ γ⁻¹ m := by
  apply LinearEquiv.ext
  intro x
  apply (residueRescale α γ m).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply, residueRescale_trans,
    mul_inv_cancel, mul_inv_cancel, residueRescale_one, LinearEquiv.refl_apply]

/-- Scalar multiplication is transported by substitution in the Laurent variable. -/
@[simp] theorem residueRescale_smul (t : R⸨X⸩) (x : ZMod m → R⸨X⸩) :
    residueRescale α γ m (t • x) = rescale α t • residueRescale α γ m x := by
  funext i
  simp [mul_smul_comm]

section Block

variable [NeZero m] {δ : Rˣ} (hc : γ ^ (m : ℤ) = α * δ ^ n)
  (τ : Rˣ)

include hc in
/-- Each ramified monomial pulls back with its signed power of the unit γ. -/
theorem residueRescale_monomial (s : ℤ) :
    residueRescale α γ m (monomial m (δ * τ) n s) =
      (↑(γ ^ s) : R) • monomial m τ n s := by
  funext i
  rw [residueRescale_apply, monomial_def, monomial_def, Pi.smul_apply]
  by_cases hi : i = (s : ZMod m)
  · subst i
    rw [Pi.single_eq_same, Pi.single_eq_same]
    simp only [rescale_single, ← TauCeti.hahnSeries_single_smul, smul_eq_mul, mul_zpow,
      Units.val_mul]
    rw [← MonomialFiber.residue_mul_turns_eq_zpow α γ hc s]
    simp only [Units.val_mul, mul_assoc]
  · simp [Pi.single_eq_of_ne hi]

include hc in
/-- Rescaling intertwines the two Frobenius maps up to the multiplier of y. -/
theorem residueRescale_frobenius (p : Rˣ) (a ℓ : ℤ) (x : ZMod m → R⸨X⸩) :
    residueRescale α γ m (frobenius m p (δ * τ) a ℓ n x) =
      (↑(δ ^ ℓ * γ ^ a) : R) • frobenius m p τ a ℓ n (residueRescale α γ m x) := by
  funext j
  obtain ⟨i, rfl⟩ := (Equiv.addRight (a : ZMod m)).surjective j
  rw [Equiv.coe_addRight]
  have hw := MonomialFiber.residue_mul_turns_eq_zpow α γ hc (a + i.val)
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
  let e := MonomialFiber.rayFiberEquiv h (α ^ (-a) * η ^ (m : ℤ)) α
  have he := congrArg Subtype.val (e.apply_symm_apply ⟨η, rfl⟩)
  simp only [e, MonomialFiber.rayFiberEquiv_apply, MonomialFiber.rayFiberEquiv_symm_apply] at he
  rw [residueRescale_frobenius _ _ (by
    rw [mul_comm α]
    exact MonomialFiber.parameterEquation h _ α (y := η) rfl), he]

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

end QPainleve.EndpointBlock
