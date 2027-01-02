/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
import QPainleve.Algebra.Group.OrderedMonomial.Basic
import TauCeti.Algebra.Group.Action.Pow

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

/-- An intertwiner up to a unit rescales every integral power by the corresponding unit power. -/
theorem apply_zpow_of_apply_eq_smul {N : Type*} [AddCommMonoid N] [Module R N]
    {z : M ≃ₗ[R] M} {z' : N ≃ₗ[R] N} {b : Rˣ} {e : M → N}
    (hc : ∀ x, e (z x) = (b : R) • z' (e x))
    (i : ℤ) (x : M) :
    e ((z ^ i) x) = (↑(b ^ i) : R) • (z' ^ i) (e x) := by
  have H : ∀ x, e (z • x) = (smulOfUnit b * z') • e x := hc
  have E := TauCeti.apply_zpow_smul H i x
  rw [(smulOfUnit_commute b z').mul_zpow, smulOfUnit_zpow] at E
  exact E

theorem smulOfUnit_mul (a b : Rˣ) :
    (smulOfUnit (a * b) : M ≃ₗ[R] M) = smulOfUnit a * smulOfUnit b :=
  map_mul (DistribMulAction.toModuleAut R M) a b

/-- Rescaling both operators acts on a Laurent monomial through its character. -/
theorem smulOfUnit_ordered (a b : Rˣ) (e g : M ≃ₗ[R] M) (i j : ℤ) :
    (smulOfUnit a * e) ^ i * (smulOfUnit b * g) ^ j =
      smulOfUnit (a ^ i * b ^ j) * (e ^ i * g ^ j) := by
  simpa only [smulOfUnit_zpow, smulOfUnit_mul] using
    (smulOfUnit_commute a e).ordered_rescale (smulOfUnit_commute b g) (smulOfUnit_commute b e) i j

end LinearEquiv
