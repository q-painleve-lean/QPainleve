/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Inverse
import Mathlib.Tactic.Ring

/-!
# The pencil of spectral cubics

Two equations with the same norm differ by a scalar multiple of the
shifted spectral coordinate. On each norm fibre this describes the exact
obstruction to interpolation over rings with zero divisors.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic.Equation

variable {R : Type*} [CommRing R] (k : Rˣ) (N : R[X]) (s t x z : R)

/-- Direction of the pencil in the two-variable polynomial ring. -/
theorem polynomial_reconstruct_sub :
    (reconstruct k N s).polynomial - (reconstruct k N t).polynomial =
      C (C (s - t)) * (C X * X + C (offset (k : R))) := by
  simp [polynomial_def, reconstruct_def, degreeLTEquiv, Fin.sum_univ_succ,
    ← C_mul_X_pow_eq_monomial, offset_def, map_ofNat]
  ring

/-- The linear equation of the pencil holds without any condition on
the zeros of the common norm. -/
theorem polynomial_sub_of_norm_eq {P Q : Equation R} (h : P.norm k = Q.norm k) :
    P.polynomial - Q.polynomial = C (C (P.b 1 - Q.b 1)) * (C X * X + C (offset (k : R))) := by
  have he := polynomial_reconstruct_sub k (Q.norm k) (P.b 1) (Q.b 1)
  rwa [reconstruct_norm, ← h, reconstruct_norm] at he

/-- Difference of evaluations in the reconstructed family. -/
theorem value_reconstruct_sub :
    (reconstruct k N s).value x z - (reconstruct k N t).value x z =
      (s - t) * (x * z + (offset (k : R)).eval x) := by
  rw [value_def, value_def, ← evalEval_sub, polynomial_reconstruct_sub]
  simp [evalEval_C]

/-- At a point, the parameter enters linearly with slope `η₀(x) + xz`. -/
theorem value_reconstruct :
    (reconstruct k N t).value x z = (reconstruct k N 0).value x z +
      t * (x * z + (offset (k : R)).eval x) := by
  have h := value_reconstruct_sub k N t 0 x z
  rw [sub_zero, sub_eq_iff_eq_add'] at h
  exact h

variable (hd : N.degree < 10) (h₀ : N.coeff 0 = 1) (h₉ : N.coeff 9 = (k : R) ^ 3)
include hd h₀ h₉

/-- A point separates the members of the pencil precisely when the
shifted spectral coordinate at that point is regular. -/
theorem injective_value_iff :
    Function.Injective (fun P : {P : Equation R // P.norm k = N} ↦ P.val.value x z) ↔
      IsRegular (x * z + (offset (k : R)).eval x) := by
  rw [← isRightRegular_iff_isRegular, ← (normFiberEquiv k N hd h₀ h₉).symm.injective_comp]
  simp only [Function.Injective, Function.comp_apply, normFiberEquiv_symm_apply]
  constructor
  · intro h a b hab
    apply h
    dsimp only at hab
    rw [value_reconstruct k N a, value_reconstruct k N b, hab]
  · intro h a b hab
    rw [value_reconstruct k N a, value_reconstruct k N b, add_right_inj] at hab
    exact h hab

/-- All values can be prescribed precisely when the slope is a unit. -/
theorem surjective_value_iff :
    Function.Surjective (fun P : {P : Equation R // P.norm k = N} ↦ P.val.value x z) ↔
      IsUnit (x * z + (offset (k : R)).eval x) := by
  rw [← (normFiberEquiv k N hd h₀ h₉).symm.surjective_comp]
  simp only [Function.Surjective, Function.comp_apply, normFiberEquiv_symm_apply]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h ((reconstruct k N 0).value x z + 1)
    rw [value_reconstruct, add_right_inj] at ha
    exact isUnit_of_mul_isUnit_right (ha ▸ isUnit_one)
  · rintro ⟨u, hu⟩ y
    refine ⟨(y - (reconstruct k N 0).value x z) * (↑u⁻¹ : R), ?_⟩
    rw [value_reconstruct, ← hu, mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]

end QPainleve.ToricQConnection.Cubic.Equation
