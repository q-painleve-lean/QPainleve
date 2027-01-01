/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import QPainleve.Algebra.Module.Submodule.Pointwise.Scalar

/-! # Normalized quantum torus monomials as linear automorphisms -/

public noncomputable section

open scoped Pointwise
open LinearEquiv LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.Operators

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    (A : Operators q (Module.End R M))

local notation "X" => (toLinearEquiv A.X)
local notation "F" => (toLinearEquiv A.F)

/-- A normalized monomial acting as a linear automorphism. -/
def character (w : ℤ × ℤ) : M ≃ₗ[R] M :=
  toLinearEquiv (Units.map A.lift.toMonoidHom (ZUnit q w))

@[simp] theorem character_toLinearMap (w : ℤ × ℤ) :
    (A.character w).toLinearMap = A.lift (Z q w) := by
  rw [← val_ZUnit]
  rfl

@[simp] theorem character_apply (w : ℤ × ℤ) (x : M) :
    A.character w x = A.lift (Z q w) x :=
  DFunLike.congr_fun (A.character_toLinearMap w) x

theorem character_eq_ordered (i j : ℤ) :
    A.character (i, j) = smulOfUnit (q ^ weight (i, j)) * (X ^ i * F ^ j) := by
  have he : generalLinearEquiv R M (A.X ^ i * A.F ^ j) = X ^ i * F ^ j := by
    rw [map_mul, map_zpow, map_zpow]
    rfl
  rw [← he]
  apply LinearEquiv.toLinearMap_injective
  rw [character_toLinearMap, lift_Z]
  rfl

theorem F_mul_X : F * X = smulOfUnit q * X * F :=
  congrArg (generalLinearEquiv R M) A.relation

theorem F_mul_inv_X : F * X⁻¹ = smulOfUnit q⁻¹ * X⁻¹ * F := by
  have he := congrArg (generalLinearEquiv R M) (A.zpow_comm 1 (-1))
  rw [one_mul, zpow_one, zpow_neg_one, zpow_neg_one] at he
  exact he

/-- Inverting a normalized monomial contributes the parity correction. -/
theorem character_inv (w : ℤ × ℤ) :
    (A.character w)⁻¹ = smulOfUnit (q ^ ε w) * A.character (-w) := by
  apply LinearEquiv.toLinearMap_injective
  change A.lift (↑(ZUnit q w)⁻¹ : Torus q) =
    (↑(q ^ ε w) : R) • A.lift (↑(ZUnit q (-w)) : Torus q)
  rw [val_inv_ZUnit, _root_.map_smul, val_ZUnit]

/-- At zero the normalized boundary operator removes the raw turn factor. -/
theorem character_neg_fst (a m : ℤ) :
    A.character (-a, m) = smulOfUnit (q ^ (-((a - 1) * (m - 1) / 2))) *
      (X ^ (-a) * F ^ m) := by
  rw [character_eq_ordered, weight_neg_fst]

/-- At infinity the parity correction in the inverse character combines
with the ordered weight to contribute a full period. -/
theorem inv_character_neg_neg (a m : ℤ) :
    (A.character (-a, -m))⁻¹ = smulOfUnit (q ^ ((a - 1) * (m - 1) / 2 + m)) *
      ((X⁻¹) ^ (-a) * F ^ m) := by
  rw [character_inv, show (-a, -m) = -(a, m) by rfl, ε_neg,
    neg_neg, character_eq_ordered, inv_zpow, ← zpow_neg, neg_neg,
    ← mul_assoc, ← smulOfUnit_mul, ← zpow_add, ε_add_weight]

/-- Normalizing an ordered monomial does not change the image of
a coefficient submodule. -/
theorem character_smul (i j : ℤ) (L : Submodule R M) :
    A.character (i, j) • L = (X ^ i * F ^ j) • L := by
  rw [character_eq_ordered, mul_smul, Submodule.smulOfUnit_smul]

/-- At infinity a submodule is fixed by the ambient boundary character
exactly when it is fixed by the turn written in the inverse coordinate. -/
theorem character_neg_neg_smul_eq_iff (a m : ℤ) (L : Submodule R M) :
    A.character (-a, -m) • L = L ↔ ((X⁻¹) ^ (-a) * F ^ m) • L = L := by
  rw [eq_comm, ← inv_smul_eq_iff, inv_character_neg_neg, mul_smul, Submodule.smulOfUnit_smul]

end QPainleve.IntegralTorus.Operators
