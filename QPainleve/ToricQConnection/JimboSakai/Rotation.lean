/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.OffDiagonal
import Mathlib.Tactic.Ring

/-!
# Lower triangular values of a product of two linear factors

For the factorization `(x I - E) L(x)`, the second factor has diagonal
leading term. Reversing the factors and scaling `E` gives the next equation.
The diagonal values at upper-right zeros and the constant terms admit
division-free formulas.
-/

public section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.JimboSakai

variable {R : Type*} [CommRing R]

/-- The diagonal-leading factor shared by the two time slices. -/
def factor (k₁ k₂ : R) (L : Matrix (Fin 2) (Fin 2) R) (x : R) :
    Matrix (Fin 2) (Fin 2) R := x • diagonal ![k₁, k₂] + L

variable (q k₁ k₂ : R) (E L : Matrix (Fin 2) (Fin 2) R) (x : R)

/-- Before moving the two zeros. -/
def before := (x • (1 : Matrix (Fin 2) (Fin 2) R) - E) * factor k₁ k₂ L x

/-- After moving the two zeros. -/
def after := factor k₁ k₂ L x * (x • (1 : Matrix (Fin 2) (Fin 2) R) - q • E)

/-- Expand the shared factor. -/
theorem factor_def : factor k₁ k₂ L x = x • diagonal ![k₁, k₂] + L := by rfl

/-- Expand the old ordered product. -/
theorem before_def : before k₁ k₂ E L x = (x • 1 - E) * factor k₁ k₂ L x := by rfl

/-- Expand the new ordered product. -/
theorem after_def :
    after q k₁ k₂ E L x = factor k₁ k₂ L x * (x • 1 - q • E) := by rfl

/-- Interchanging the factors solves the cleared compatibility equation. -/
theorem horizontal :
    (x • 1 - E) * after q k₁ k₂ E L x =
      before k₁ k₂ E L x * (x • 1 - q • E) := by
  rw [before_def, after_def, Matrix.mul_assoc]

/-- Slope and intercept of the old off-diagonal entry. -/
@[simp] theorem before_apply_zero_one :
    before k₁ k₂ E L x 0 1 =
      (L 0 1 - k₂ * E 0 1) * x - (E 0 0 * L 0 1 + E 0 1 * L 1 1) := by
  simp [before, factor, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Slope and intercept after the rotation. -/
@[simp] theorem after_apply_zero_one :
    after q k₁ k₂ E L x 0 1 =
      (L 0 1 - q * k₁ * E 0 1) * x - q * (L 0 0 * E 0 1 + L 0 1 * E 1 1) := by
  simp [after, factor, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The product of the intercepts expressed in terms of spectral invariants. -/
theorem before_mul_after_zero :
    before k₁ k₂ E L 0 0 1 * after q k₁ k₂ E L 0 0 1 =
      q * (E.det * L 0 1 ^ 2 + E 0 1 * L 0 1 * (E * L).trace + E 0 1 ^ 2 * L.det) := by
  simp only [before, after, factor, zero_smul, zero_add, zero_sub, neg_mul, mul_neg,
    Matrix.mul_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_neg,
    mul_left_comm ((E * L) 0 1) q, Matrix.mul_apply_zero_one_mul_swap]

/-- At the old upper-right root both diagonal values have division-free formulas. -/
theorem before_diagonal (h : before k₁ k₂ E L x 0 1 = 0) :
    L 0 1 * before k₁ k₂ E L x 0 0 = E 0 1 * (factor k₁ k₂ L x).det ∧
    E 0 1 * before k₁ k₂ E L x 1 1 = L 0 1 * (x • 1 - E).det := by
  let P := x • 1 - E
  let F := factor k₁ k₂ L x
  have he : P 0 1 = - E 0 1 := by simp [P]
  have hl : F 0 1 = L 0 1 := by simp [F, factor]
  constructor
  · simpa only [he, hl, neg_neg] using!
      Matrix.mul_apply_zero_zero_of_mul_apply_zero_one_eq_zero P F h
  · simpa only [he, hl, neg_mul, neg_inj] using!
      Matrix.mul_apply_one_one_of_mul_apply_zero_one_eq_zero P F h

/-- Analogous formulas at the new upper-right root, with the scaled factor. -/
theorem after_diagonal (h : after q k₁ k₂ E L x 0 1 = 0) :
    q * E 0 1 * after q k₁ k₂ E L x 0 0 = L 0 1 * (x • 1 - q • E).det ∧
    L 0 1 * after q k₁ k₂ E L x 1 1 = q * E 0 1 * (factor k₁ k₂ L x).det := by
  let P := x • 1 - q • E
  let F := factor k₁ k₂ L x
  have he : P 0 1 = -(q * E 0 1) := by simp [P]
  have hl : F 0 1 = L 0 1 := by simp [F, factor]
  constructor
  · simpa only [he, hl, neg_mul, neg_inj] using!
      Matrix.mul_apply_zero_zero_of_mul_apply_zero_one_eq_zero F P h
  · simpa only [he, hl, neg_neg] using!
      Matrix.mul_apply_one_one_of_mul_apply_zero_one_eq_zero F P h

end QPainleve.ToricQConnection.JimboSakai
