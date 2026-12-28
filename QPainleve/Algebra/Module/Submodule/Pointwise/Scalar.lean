/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Equiv.Scalar
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-! # Pointwise translates by rescaled linear equivalences -/

public section

open scoped Pointwise

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

@[simp] theorem smulOfUnit_smul (a : Rˣ) (P : Submodule R M) :
    LinearEquiv.smulOfUnit (M := M) a • P = P := by
  change a • P = P
  exact smul_eq_self a

/-- Scalar changes of the two operators leave every translated
submodule unchanged, including translates by negative powers. -/
theorem ordered_smulOfUnit_zpow_smul (a b : Rˣ) (e g : M ≃ₗ[R] M) (i j k : ℤ)
    (P : Submodule R M) :
    ((LinearEquiv.smulOfUnit a * e) ^ i * (LinearEquiv.smulOfUnit b * g) ^ j) ^ k • P =
      (e ^ i * g ^ j) ^ k • P := by
  rw [LinearEquiv.smulOfUnit_ordered, (LinearEquiv.smulOfUnit_commute _ _).mul_zpow,
    LinearEquiv.smulOfUnit_zpow, mul_smul, smulOfUnit_smul]

end Submodule
