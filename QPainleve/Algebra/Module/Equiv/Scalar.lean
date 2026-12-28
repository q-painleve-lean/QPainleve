/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-! # Scalar automorphisms in products of linear equivalences -/

public section

namespace LinearEquiv

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

theorem smulOfUnit_commute (a : Rˣ) (e : M ≃ₗ[R] M) :
    Commute (smulOfUnit a) e :=
  LinearEquiv.ext fun x ↦ (e.map_smul (a : R) x).symm

@[simp] theorem smulOfUnit_one : (smulOfUnit (1 : Rˣ) : M ≃ₗ[R] M) = 1 :=
  map_one (DistribMulAction.toModuleAut R M)

@[simp] theorem smulOfUnit_pow (a : Rˣ) (j : ℕ) :
    (smulOfUnit a : M ≃ₗ[R] M) ^ j = smulOfUnit (a ^ j) :=
  (map_pow (DistribMulAction.toModuleAut R M) a j).symm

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
  rw [(smulOfUnit_commute a e).mul_zpow, (smulOfUnit_commute b g).mul_zpow,
    smulOfUnit_zpow, smulOfUnit_zpow, smulOfUnit_mul, mul_assoc,
    ← mul_assoc (e ^ i), (smulOfUnit_commute (b ^ j) (e ^ i)).symm.eq, mul_assoc, mul_assoc]

end LinearEquiv
