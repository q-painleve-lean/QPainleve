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
def characterAction (w : ℤ × ℤ) : M ≃ₗ[R] M :=
  toLinearEquiv (Units.map A.lift.toMonoidHom (ZUnit q w))

@[simp] theorem characterAction_toLinearMap (w : ℤ × ℤ) :
    (A.characterAction w).toLinearMap = A.lift (Z q w) := by
  rw [← val_ZUnit]
  rfl

@[simp] theorem characterAction_apply (w : ℤ × ℤ) (x : M) :
    A.characterAction w x = A.lift (Z q w) x :=
  DFunLike.congr_fun (A.characterAction_toLinearMap w) x

@[simp] theorem characterAction_zero : A.characterAction 0 = 1 := by
  apply LinearEquiv.toLinearMap_injective
  rw [characterAction_toLinearMap, Z_zero, map_one]
  rfl

/-- Composition of the normalized operators acts by the twisted product. -/
@[simp] theorem characterAction_mul (w v : ℤ × ℤ) :
    A.characterAction w * A.characterAction v =
      smulOfUnit (q ^ twist w v) * A.characterAction (w + v) := by
  apply LinearEquiv.toLinearMap_injective
  change (A.characterAction w).toLinearMap * (A.characterAction v).toLinearMap =
    (↑(q ^ twist w v) : R) • (A.characterAction (w + v)).toLinearMap
  rw [characterAction_toLinearMap, characterAction_toLinearMap, characterAction_toLinearMap,
    ← map_mul, Z_mul, _root_.map_smul]

theorem characterAction_eq_ordered (i j : ℤ) :
    A.characterAction (i, j) = smulOfUnit (q ^ weight (i, j)) * (X ^ i * F ^ j) := by
  have he : generalLinearEquiv R M (A.X ^ i * A.F ^ j) = X ^ i * F ^ j := by
    rw [map_mul, map_zpow, map_zpow]
    rfl
  rw [← he]
  apply LinearEquiv.toLinearMap_injective
  rw [characterAction_toLinearMap, lift_Z]
  rfl

/-- Inverting a normalized monomial contributes the parity correction. -/
theorem characterAction_inv (w : ℤ × ℤ) :
    (A.characterAction w)⁻¹ = smulOfUnit (q ^ ε w) * A.characterAction (-w) := by
  apply LinearEquiv.toLinearMap_injective
  change A.lift (↑(ZUnit q w)⁻¹ : Torus q) =
    (↑(q ^ ε w) : R) • A.lift (↑(ZUnit q (-w)) : Torus q)
  rw [val_inv_ZUnit, _root_.map_smul, val_ZUnit]

/-- Normalizing an ordered monomial does not change the image of
a coefficient submodule. -/
theorem characterAction_smul (i j : ℤ) (L : Submodule R M) :
    A.characterAction (i, j) • L = (X ^ i * F ^ j) • L := by
  rw [characterAction_eq_ordered, mul_smul, Submodule.smulOfUnit_smul]

/-- A character fixes a submodule precisely when the ordered monomial
of opposite exponent fixes it. -/
theorem characterAction_smul_eq_iff_neg (i j : ℤ) (L : Submodule R M) :
    A.characterAction (i, j) • L = L ↔ (X ^ (-i) * F ^ (-j)) • L = L := by
  rw [eq_comm, ← inv_smul_eq_iff, characterAction_inv, mul_smul, Submodule.smulOfUnit_smul]
  rw [show -(i, j) = (-i, -j) by rfl, characterAction_smul]

/-- At zero the normalized boundary operator removes the raw turn factor. -/
theorem characterAction_neg_fst (a m : ℤ) :
    A.characterAction (-a, m) = smulOfUnit (q ^ (-((a - 1) * (m - 1) / 2))) *
      (X ^ (-a) * F ^ m) := by
  rw [characterAction_eq_ordered, weight_neg_fst]

/-- At infinity the parity correction in the inverse character combines
with the ordered weight to contribute a full period. -/
theorem inv_characterAction_neg_neg (a m : ℤ) :
    (A.characterAction (-a, -m))⁻¹ = smulOfUnit (q ^ ((a - 1) * (m - 1) / 2 + m)) *
      ((X⁻¹) ^ (-a) * F ^ m) := by
  rw [characterAction_inv, show (-a, -m) = -(a, m) by rfl, ε_neg,
    neg_neg, characterAction_eq_ordered, inv_zpow, ← zpow_neg, neg_neg,
    ← mul_assoc, ← smulOfUnit_mul, ← zpow_add, ε_add_weight]

/-- At infinity a submodule is fixed by the ambient boundary character
exactly when it is fixed by the turn written in the inverse coordinate. -/
theorem characterAction_neg_neg_smul_eq_iff (a m : ℤ) (L : Submodule R M) :
    A.characterAction (-a, -m) • L = L ↔ ((X⁻¹) ^ (-a) * F ^ m) • L = L := by
  rw [characterAction_smul_eq_iff_neg, neg_neg, neg_neg, inv_zpow, ← zpow_neg, neg_neg]

end QPainleve.IntegralTorus.Operators
