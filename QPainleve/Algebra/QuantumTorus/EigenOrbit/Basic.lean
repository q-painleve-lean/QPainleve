/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import TauCeti.Algebra.Group.Action.Pow

/-! # The integral torus action on an orbit of eigenlines

With the convention F X = q X F, the eigenvalue at position j is
q^(-j) times the eigenvalue at zero. The action exists without
assuming that these eigenvalues are distinct.
-/

public noncomputable section

open Module Finsupp LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus

variable {R : Type*} [CommSemiring R] (q a : Rˣ)

/-- The orbit based at the unit eigenvalue a, with F acting by translation by one. -/
def eigenOrbit : Operators q (Module.End R (ℤ →₀ R)) where
  X := by
    classical
    exact ofLinearEquiv (finsuppLequivDFinsupp R ≪≫ₗ
      DFinsupp.mapRange.linearEquiv (fun j ↦ LinearEquiv.smulOfUnit (q ^ (-j) * a)) ≪≫ₗ
      (finsuppLequivDFinsupp R).symm)
  F := ofLinearEquiv (Finsupp.domLCongr (Equiv.addRight 1))
  relation := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    ext j
    change (↑(q ^ (-(j - 1)) * a) : R) * x (j - 1) =
      (q : R) * (↑(q ^ (-j) * a) * x (j - 1))
    rw [neg_sub, sub_eq_add_neg, zpow_add, zpow_one, Units.val_mul, Units.val_mul, Units.val_mul,
      mul_assoc, mul_assoc, mul_assoc]

namespace eigenOrbit

@[simp] theorem X_apply (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).X • x) j = (↑(q ^ (-j) * a) : R) * x j := by rfl

@[simp] theorem F_apply (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).F • x) j = x (j - 1) := by rfl

@[simp] theorem F_single (j : ℤ) (x : R) :
    (eigenOrbit q a).F • single j x = single (j + 1) x :=
  Finsupp.domLCongr_single (Equiv.addRight 1) j x

@[simp] theorem F_zpow_single (n j : ℤ) (x : R) :
    (eigenOrbit q a).F ^ n • single j x = single (j + n) x := by
  simpa using TauCeti.zpow_smul_eq_add_zsmul (fun k ↦ F_single q a k x) n j

@[simp] theorem F_zpow_apply (n : ℤ) (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).F ^ n • x) j = x (j - n) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [smul_add, add_apply, hy, hz, add_apply]
  | single i c => simp only [F_zpow_single, single_apply, sub_eq_iff_eq_add]

@[simp] theorem X_zpow_apply (n : ℤ) (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).X ^ n • x) j = (↑((q ^ (-j) * a) ^ n) : R) * x j :=
  TauCeti.apply_zpow_smul (f := fun y : ℤ →₀ R ↦ y j) (a := (eigenOrbit q a).X)
    (b := q ^ (-j) * a) (fun _ ↦ rfl) n x

@[simp] theorem X_zpow_single (n j : ℤ) (x : R) :
    (eigenOrbit q a).X ^ n • single j x = (↑((q ^ (-j) * a) ^ n) : R) • single j x := by
  ext i
  simp only [X_zpow_apply, smul_apply, smul_eq_mul, single_apply]
  split <;> simp_all

@[simp] theorem F_zpow_inv_single (n j : ℤ) (x : R) :
    ((eigenOrbit q a).F ^ n)⁻¹ • single j x = single (j - n) x := by
  rw [← zpow_neg, F_zpow_single, sub_eq_add_neg]

@[simp] theorem F_zpow_inv_apply (n : ℤ) (x : ℤ →₀ R) (j : ℤ) :
    (((eigenOrbit q a).F ^ n)⁻¹ • x) j = x (j + n) := by
  rw [← zpow_neg, F_zpow_apply, sub_neg_eq_add]

@[simp] theorem X_zpow_inv_single (n j : ℤ) (x : R) :
    ((eigenOrbit q a).X ^ n)⁻¹ • single j x =
      (↑(((q ^ (-j) * a) ^ n)⁻¹) : R) • single j x := by
  rw [← zpow_neg, X_zpow_single, zpow_neg]

@[simp] theorem X_zpow_inv_apply (n : ℤ) (x : ℤ →₀ R) (j : ℤ) :
    (((eigenOrbit q a).X ^ n)⁻¹ • x) j = (↑(((q ^ (-j) * a) ^ n)⁻¹) : R) * x j := by
  rw [← zpow_neg, X_zpow_apply, zpow_neg]

@[simp] theorem X_single (j : ℤ) (x : R) :
    (eigenOrbit q a).X • single j x = (↑(q ^ (-j) * a) : R) • single j x := by
  simpa only [zpow_one] using X_zpow_single q a 1 j x

@[simp] theorem F_inv_single (j : ℤ) (x : R) :
    (eigenOrbit q a).F⁻¹ • single j x = single (j - 1) x := by
  simpa only [zpow_one] using F_zpow_inv_single q a 1 j x

@[simp] theorem F_inv_apply (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).F⁻¹ • x) j = x (j + 1) := by
  simpa only [zpow_one] using F_zpow_inv_apply q a 1 x j

@[simp] theorem X_inv_single (j : ℤ) (x : R) :
    (eigenOrbit q a).X⁻¹ • single j x = (↑((q ^ (-j) * a)⁻¹) : R) • single j x := by
  simpa only [zpow_one] using X_zpow_inv_single q a 1 j x

@[simp] theorem X_inv_apply (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).X⁻¹ • x) j = (↑((q ^ (-j) * a)⁻¹) : R) * x j := by
  simpa only [zpow_one] using X_zpow_inv_apply q a 1 x j

variable {q}

/-- Distinct orbit positions have distinct unit eigenvalues for q of infinite order. -/
theorem injective_weights (a : Rˣ) (hq : ¬ IsOfFinOrder q) :
    Function.Injective fun j : ℤ ↦ (↑(q ^ (-j) * a) : R) := by
  intro i j h
  exact neg_injective ((injective_zpow_iff_not_isOfFinOrder.mpr hq)
    (mul_right_cancel (Units.ext h)))

end eigenOrbit

end QPainleve.IntegralTorus
