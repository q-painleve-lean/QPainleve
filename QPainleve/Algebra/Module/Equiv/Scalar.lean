/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
import QPainleve.Algebra.Group.OrderedMonomial.Basic

/-! # Scalar automorphisms in products of linear equivalences -/

public section

namespace LinearEquiv

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

theorem smulOfUnit_commute (a : Rˣ) (e : M ≃ₗ[R] M) :
    Commute (smulOfUnit a) e :=
  LinearEquiv.ext fun x ↦ (e.map_smul (a : R) x).symm

@[simp] theorem smulOfUnit_one : (smulOfUnit (1 : Rˣ) : M ≃ₗ[R] M) = 1 :=
  map_one (DistribMulAction.toModuleAut R M)

@[simp] theorem smulOfUnit_zpow (a : Rˣ) (j : ℤ) :
    (smulOfUnit a : M ≃ₗ[R] M) ^ j = smulOfUnit (a ^ j) :=
  (map_zpow (DistribMulAction.toModuleAut R M) a j).symm

theorem smulOfUnit_mul (a b : Rˣ) :
    (smulOfUnit (a * b) : M ≃ₗ[R] M) = smulOfUnit a * smulOfUnit b :=
  map_mul (DistribMulAction.toModuleAut R M) a b

/-- Rescaling both operators acts on a Laurent monomial through its character. -/
theorem smulOfUnit_ordered (a b : Rˣ) (e g : M ≃ₗ[R] M) (i j : ℤ) :
    (smulOfUnit a * e) ^ i * (smulOfUnit b * g) ^ j =
      smulOfUnit (a ^ i * b ^ j) * (e ^ i * g ^ j) := by
  simpa only [smulOfUnit_zpow, smulOfUnit_mul] using
    (smulOfUnit_commute a e).ordered_rescale (smulOfUnit_commute b g) (smulOfUnit_commute b e) i j

/-- The commutation scalar for integral powers depends on the product of the exponents. -/
theorem zpow_mul_zpow_of_mul_eq_smulOfUnit {z g : M ≃ₗ[R] M} {q : Rˣ}
    (h : g * z = smulOfUnit q * z * g) (i j : ℤ) :
    g ^ i * z ^ j = smulOfUnit (q ^ (i * j)) * z ^ j * g ^ i := by
  simpa only [smulOfUnit_zpow] using
    (smulOfUnit_commute q z).zpow_mul_zpow_of_mul_eq (smulOfUnit_commute q g) h i j

/-- Reversing the coordinate reverses the commutation scalar. -/
theorem mul_inv_of_mul_eq_smulOfUnit {z g : M ≃ₗ[R] M} {q : Rˣ}
    (h : g * z = smulOfUnit q * z * g) :
    g * z⁻¹ = smulOfUnit q⁻¹ * z⁻¹ * g := by
  simpa only [one_mul, zpow_one, zpow_neg_one] using zpow_mul_zpow_of_mul_eq_smulOfUnit h 1 (-1)

end LinearEquiv
