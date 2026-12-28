/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.OfFn
import TauCeti.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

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
  by classical exact ofFn 3 ![a, (z - a - b * (u : R) ^ 2) * (↑u⁻¹ : R), b]

/-- Coefficient formula for the interpolating polynomial. -/
theorem quadraticThrough_def :
    quadraticThrough a b u z =
      C a + C ((z - a - b * (u : R) ^ 2) * (↑u⁻¹ : R)) * X + C b * X ^ 2 := by
  classical
  rw [quadraticThrough, ofFn_eq_sum_monomial, Fin.sum_univ_succ, Fin.sum_univ_two]
  simp [← C_mul_X_pow_eq_monomial, add_assoc]

/-- The interpolating polynomial has degree at most two. -/
theorem natDegree_quadraticThrough_le : (quadraticThrough a b u z).natDegree ≤ 2 := by
  classical
  unfold quadraticThrough
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1 ≤ 3) _)

@[simp] theorem coeff_zero_quadraticThrough : (quadraticThrough a b u z).coeff 0 = a := by
  classical
  rw [quadraticThrough, ofFn_coeff_eq_val_of_lt _ (by decide)]
  rfl

@[simp] theorem coeff_one_quadraticThrough :
    (quadraticThrough a b u z).coeff 1 = (z - a - b * (u : R) ^ 2) * (↑u⁻¹ : R) := by
  classical
  rw [quadraticThrough, ofFn_coeff_eq_val_of_lt _ (by decide)]
  rfl

@[simp] theorem coeff_two_quadraticThrough : (quadraticThrough a b u z).coeff 2 = b := by
  classical
  rw [quadraticThrough, ofFn_coeff_eq_val_of_lt _ (by decide)]
  rfl

@[simp] theorem eval_quadraticThrough : (quadraticThrough a b u z).eval (u : R) = z := by
  simp only [quadraticThrough_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_assoc, Units.inv_mul, mul_one]
  ring

/-- Specializing the data commutes with interpolation at a unit. -/
@[simp] theorem map_quadraticThrough {S : Type*} [CommRing S] (φ : R →+* S) :
    (quadraticThrough a b u z).map φ =
      quadraticThrough (φ a) (φ b) (Units.map φ u) (φ z) := by
  rw [quadraticThrough_def, quadraticThrough_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  simp only [map_sub, map_mul, map_pow]
  rfl

/-- Uniqueness with the prescribed data. -/
theorem eq_quadraticThrough_iff (p : R[X]) :
    p = quadraticThrough a b u z ↔
      p.natDegree ≤ 2 ∧ p.coeff 0 = a ∧ p.coeff 2 = b ∧ p.eval (u : R) = z := by
  constructor
  · rintro rfl
    exact ⟨natDegree_quadraticThrough_le .., coeff_zero_quadraticThrough ..,
      coeff_two_quadraticThrough .., eval_quadraticThrough ..⟩
  rintro ⟨hp, h₀, h₂, hu⟩
  rw [eval_eq_of_natDegree_le_two hp, h₀, h₂] at hu
  have hm : p.coeff 1 = (z - a - b * (u : R) ^ 2) * (↑u⁻¹ : R) := by
    apply u.isUnit.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul, mul_one]
    linear_combination hu
  classical
  have hp' : p.natDegree < 3 := Nat.lt_succ_of_le hp
  refine (ofFn_comp_toFn_eq_id_of_natDegree_lt hp').symm.trans ?_
  unfold quadraticThrough
  congr 1
  funext i
  fin_cases i
  · exact h₀
  · exact hm
  · exact h₂

end Polynomial
