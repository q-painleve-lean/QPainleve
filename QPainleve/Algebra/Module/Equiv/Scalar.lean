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

/-- Reversing the coordinate reverses the commutation scalar. -/
theorem mul_inv_of_mul_eq_smulOfUnit {z g : M ≃ₗ[R] M} {q : Rˣ}
    (h : g * z = smulOfUnit q⁻¹ * z * g) :
    g * z⁻¹ = smulOfUnit q * z⁻¹ * g := by
  apply mul_left_cancel (a := z)
  rw [← mul_assoc z _ g, ← mul_assoc z (smulOfUnit q),
    ← (smulOfUnit_commute q z).eq,
    mul_assoc (smulOfUnit q) z, mul_inv_cancel, mul_one]
  apply mul_right_cancel (b := z)
  rw [mul_assoc, mul_assoc g, inv_mul_cancel, mul_one, mul_assoc _ g, h,
    ← mul_assoc (smulOfUnit q) _ g, ← mul_assoc, ← smulOfUnit_mul,
    mul_inv_cancel, smulOfUnit_one, one_mul]

end LinearEquiv
