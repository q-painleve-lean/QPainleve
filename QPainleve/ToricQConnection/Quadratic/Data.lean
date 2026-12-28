/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# The quadratic spectral equation at a marked point

For `Z² + a(X) Z + b(X)`, take a point `(ξ,w)` above the torus and
the distinguished zero `λ` of `b`. Evaluating the monic quotient at `λ`
gives the correction term without dividing by the difference `λ - ξ`.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Quadratic

/-- An affine spectral point with invertible second coordinate and a marked
zero of the constant coefficient. The two base coordinates may coincide. -/
@[ext] structure Data (R : Type*) [CommRing R] where
  /-- Linear coefficient of the spectral equation. -/
  a : R[X]
  /-- Constant coefficient of the spectral equation. -/
  b : R[X]
  /-- Base coordinate of the spectral point. -/
  ξ : R
  /-- Second coordinate of the spectral point. -/
  w : Rˣ
  /-- Marked root of the norm. -/
  mark : R
  /-- Incidence with the spectral curve. -/
  point : (w : R) ^ 2 + a.eval ξ * (w : R) + b.eval ξ = 0
  /-- The marked root lies over the zero section. -/
  root : b.eval mark = 0

namespace Data

variable {R : Type*} [CommRing R] (P : Data R)

/-- The point condition gives the value prescribed for the remaining interpolation. -/
theorem eval_a_at_point (P : Data R) :
    P.a.eval P.ξ = -(P.w : R) - P.b.eval P.ξ * (↑P.w⁻¹ : R) := by
  apply P.w.isUnit.mul_left_inj.mp
  rw [sub_mul, mul_assoc, Units.inv_mul, mul_one]
  linear_combination P.point

/-- Divided difference of the spectral equation at the second coordinate. -/
def quotient : R[X] :=
  (C (P.w : R) ^ 2 + P.a * C (P.w : R) + P.b) /ₘ (X - C P.ξ)

/-- Polynomial formula for the divided difference. -/
theorem quotient_def :
    P.quotient = (C (P.w : R) ^ 2 + P.a * C (P.w : R) + P.b) /ₘ (X - C P.ξ) := by rfl

/-- Exact division follows from incidence. -/
@[simp] theorem mul_quotient :
    (X - C P.ξ) * P.quotient = C (P.w : R) ^ 2 + P.a * C (P.w : R) + P.b := by
  rw [quotient_def, mul_divByMonic_eq_iff_isRoot, IsRoot.def]
  simpa using P.point

/-- The correction for the value of the second basis section at the marked root. -/
def correction : R := (↑P.w⁻¹ : R) * P.quotient.eval P.mark

/-- The correction uses only the inverse of `w`. -/
theorem correction_def :
    P.correction = (↑P.w⁻¹ : R) * P.quotient.eval P.mark := by rfl

/-- The marked value of the divided difference. -/
@[simp] theorem eval_quotient :
    P.quotient.eval P.mark = (P.w : R) * P.correction := by
  rw [correction_def, ← mul_assoc, Units.mul_inv, one_mul]

/-- At the marked root the correction satisfies the unnormalized section equation. -/
theorem sub_mul_correction : (P.mark - P.ξ) * P.correction = (P.w : R) + P.a.eval P.mark := by
  have he := congrArg (Polynomial.eval P.mark) P.mul_quotient
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_quotient, eval_add, eval_pow, P.root] at he
  apply P.w.isUnit.mul_right_inj.mp
  linear_combination he

/-- The first diagonal entry in the basis adapted to the spectral point. -/
def diagonalEntry : R[X] := (X - C P.ξ) * C P.correction - C (P.w : R) - P.a

/-- Expand the first diagonal entry. -/
theorem diagonalEntry_def :
    P.diagonalEntry = (X - C P.ξ) * C P.correction - C (P.w : R) - P.a := by rfl

/-- The first diagonal entry vanishes at the marked root. -/
@[simp] theorem eval_diagonalEntry : P.diagonalEntry.eval P.mark = 0 := by
  simp [diagonalEntry_def, sub_mul_correction]

/-- The upper-right entry in the basis adapted to the spectral point. -/
def upper : R[X] :=
  (C P.correction * (C (P.w : R) - P.diagonalEntry) - P.quotient) /ₘ (X - C P.mark)

/-- Expand the second monic quotient. -/
theorem upper_def :
    P.upper = (C P.correction * (C (P.w : R) - P.diagonalEntry) - P.quotient) /ₘ
      (X - C P.mark) := by rfl

/-- The upper-right numerator vanishes at the marked root. -/
@[simp] theorem mul_upper :
    (X - C P.mark) * P.upper = C P.correction * (C (P.w : R) - P.diagonalEntry) - P.quotient := by
  rw [upper_def, mul_divByMonic_eq_iff_isRoot, IsRoot.def]
  simp [mul_comm]

end Data

end QPainleve.ToricQConnection.Quadratic
