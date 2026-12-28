/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Quadratic interpolation at an invertible argument

The constant and quadratic coefficients together with a value at one
unit determine the polynomial, including when its degree drops.
-/

public noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] (a b : R) (u : Rˣ) (z : R)

/-- Polynomial with outer coefficients `a, b` and value `z` at `u`. -/
def quadraticThrough : R[X] :=
  C a + C ((z - a - b * (u : R) ^ 2) * (↑u⁻¹ : R)) * X + C b * X ^ 2

/-- Coefficient formula for the interpolating polynomial. -/
theorem quadraticThrough_def :
    quadraticThrough a b u z =
      C a + C ((z - a - b * (u : R) ^ 2) * (↑u⁻¹ : R)) * X + C b * X ^ 2 := by rfl

/-- The interpolating polynomial has degree at most two. -/
theorem natDegree_quadraticThrough_le : (quadraticThrough a b u z).natDegree ≤ 2 := by
  nontriviality R
  rw [quadraticThrough_def]
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
    ((natDegree_C_mul_le _ _).trans (by simp))

@[simp] theorem coeff_zero_quadraticThrough : (quadraticThrough a b u z).coeff 0 = a := by
  simp [quadraticThrough_def]

@[simp] theorem coeff_two_quadraticThrough : (quadraticThrough a b u z).coeff 2 = b := by
  rw [quadraticThrough_def, coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_mul_X]
  simp only [coeff_C, OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, zero_add]

@[simp] theorem eval_quadraticThrough : (quadraticThrough a b u z).eval (u : R) = z := by
  simp only [quadraticThrough_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_assoc, Units.inv_mul, mul_one]
  ring

/-- Uniqueness with the prescribed data. -/
theorem eq_quadraticThrough_iff (p : R[X]) :
    p = quadraticThrough a b u z ↔
      p.natDegree ≤ 2 ∧ p.coeff 0 = a ∧ p.coeff 2 = b ∧ p.eval (u : R) = z := by
  constructor
  · rintro rfl
    exact ⟨natDegree_quadraticThrough_le .., coeff_zero_quadraticThrough ..,
      coeff_two_quadraticThrough .., eval_quadraticThrough ..⟩
  rintro ⟨hp, h₀, h₂, hu⟩
  have hq := natDegree_quadraticThrough_le a b u z
  have he := eval_quadraticThrough a b u z
  rw [eval_eq_of_natDegree_le_two hp, h₀, h₂] at hu
  rw [eval_eq_of_natDegree_le_two hq, coeff_zero_quadraticThrough,
    coeff_two_quadraticThrough] at he
  ext n
  by_cases hn : n ≤ 2
  · interval_cases n
    · rw [coeff_zero_quadraticThrough, h₀]
    · apply u.isUnit.mul_left_inj.mp
      linear_combination hu - he
    · rw [coeff_two_quadraticThrough, h₂]
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hn)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt (lt_of_not_ge hn))]

end Polynomial
