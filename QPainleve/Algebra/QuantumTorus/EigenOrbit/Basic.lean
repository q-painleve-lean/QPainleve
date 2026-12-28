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

@[simp] theorem X_single (j : ℤ) (x : R) :
    (eigenOrbit q a).X • single j x = (↑(q ^ (-j) * a) : R) • single j x := by
  ext i
  by_cases hi : j = i
  · subst i
    simp
  · simp [hi]

@[simp] theorem F_single (j : ℤ) (x : R) :
    (eigenOrbit q a).F • single j x = single (j + 1) x :=
  Finsupp.domLCongr_single (Equiv.addRight 1) j x

@[simp] theorem F_zpow_single (n j : ℤ) (x : R) :
    (eigenOrbit q a).F ^ n • single j x = single (j + n) x := by
  simpa using TauCeti.zpow_smul_eq_add_zsmul (fun k ↦ F_single q a k x) n j

@[simp] theorem F_zpow_apply (n : ℤ) (x : ℤ →₀ R) (j : ℤ) :
    ((eigenOrbit q a).F ^ n • x) j = x (j - n) := by
  induction n using Int.inductionOn' (b := 0) generalizing j with
  | zero => simp
  | succ k _ ih =>
    rw [add_comm, zpow_one_add, mul_smul, F_apply, ih, sub_sub]
  | pred k _ ih =>
    have h := ih (j + 1)
    rw [show (eigenOrbit q a).F ^ k = (eigenOrbit q a).F ^ (1 + (k - 1)) by
      rw [← add_sub_assoc, add_comm, add_sub_cancel_right]] at h
    rw [zpow_one_add, mul_smul, F_apply, add_sub_cancel_right] at h
    convert h using 2
    omega

variable {q}

/-- Distinct orbit positions have distinct unit eigenvalues for q of infinite order. -/
theorem injective_weights (a : Rˣ) (hq : ¬ IsOfFinOrder q) :
    Function.Injective fun j : ℤ ↦ (↑(q ^ (-j) * a) : R) := by
  intro i j h
  exact neg_injective ((injective_zpow_iff_not_isOfFinOrder.mpr hq)
    (mul_right_cancel (Units.ext h)))

end eigenOrbit

end QPainleve.IntegralTorus
