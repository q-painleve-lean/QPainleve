/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Off-diagonal entries under interchange of two factors

In size two the two upper-right entries have a product determined by the
individual upper-right entries, the determinants and the trace of the product.
When one product is lower triangular its diagonal entries satisfy two further
identities. No division is required.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)

/-- An invariant formula for the product of the upper-right entries in both orders. -/
theorem mul_apply_zero_one_mul_swap :
    (A * B) 0 1 * (B * A) 0 1 =
      A.det * B 0 1 ^ 2 + A 0 1 * B 0 1 * (A * B).trace + A 0 1 ^ 2 * B.det := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- At a zero of the upper-right entry, the first diagonal entry can be
computed from the determinant of the second factor. -/
theorem mul_apply_zero_zero_of_mul_apply_zero_one_eq_zero (h : (A * B) 0 1 = 0) :
    B 0 1 * (A * B) 0 0 = -(A 0 1) * B.det := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
  linear_combination B 0 0 * h

/-- The second diagonal entry is controlled by the determinant of the first factor. -/
theorem mul_apply_one_one_of_mul_apply_zero_one_eq_zero (h : (A * B) 0 1 = 0) :
    A 0 1 * (A * B) 1 1 = -(B 0 1) * A.det := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h ⊢
  linear_combination A 1 1 * h

end Matrix
