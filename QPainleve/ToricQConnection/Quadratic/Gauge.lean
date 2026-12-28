/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Degree
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Changing the marked factor in the quadratic matrix

The first column is divisible by the marked linear polynomial. Cancelling
it and scaling the first row by an arbitrary polynomial gives a regular
matrix. The time change uses `q X - λ` for the new factor.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix nonZeroDivisors

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R : Type*} [CommRing R] (P : Data R) (t : R[X])

/-- Divide the first column by the marked factor and multiply the first row by `t`. -/
def modified : Matrix (Fin 2) (Fin 2) R[X] :=
  !![t * (P.diagonalEntry /ₘ (X - C P.mark)), t * P.upper;
    X - C P.ξ, C (P.w : R) - C P.correction * (X - C P.ξ)]

/-- Expand the regular matrix after the change of frame. -/
theorem modified_def :
    P.modified t =
      !![t * (P.diagonalEntry /ₘ (X - C P.mark)), t * P.upper;
        X - C P.ξ, C (P.w : R) - C P.correction * (X - C P.ξ)] := by rfl

/-- The diagonal loses one degree before rescaling, and the second row has degree at most one. -/
theorem natDegree_modified (ha : P.a.natDegree ≤ 2) (hb : P.b.natDegree ≤ 4) (i j : Fin 2) :
    (P.modified t i j).natDegree ≤
      (if i = 0 then t.natDegree else 0) + if i = 0 ∧ j = 1 then 2 else 1 := by
  nontriviality R
  rw [modified_def]
  fin_cases i <;> fin_cases j
  · apply natDegree_mul_le.trans
    apply Nat.add_le_add_left
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    exact Nat.sub_le_iff_le_add.mpr (P.natDegree_diagonalEntry ha (by decide))
  · exact natDegree_mul_le.trans
      (Nat.add_le_add_left (P.natDegree_upper (ha.trans (by decide)) hb) _)
  · change (X - C P.ξ).natDegree ≤ 1
    simp
  · change (C (P.w : R) - C P.correction * (X - C P.ξ)).natDegree ≤ 1
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

/-- Cleared change of frame, valid at the marked root itself. -/
theorem modified_mul_diagonal :
    P.modified t * diagonal ![X - C P.mark, 1] = diagonal ![t, 1] * P.matrix := by
  have he : (X - C P.mark) * (P.diagonalEntry /ₘ (X - C P.mark)) = P.diagonalEntry :=
    mul_divByMonic_eq_iff_isRoot.mpr P.eval_diagonalEntry
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [modified_def, matrix_def, mul_assoc, mul_comm, mul_left_comm] using
      congrArg (t * ·) he
  all_goals simp [modified_def, matrix_def, mul_comm]

/-- Changing the marked factor replaces it in the norm. -/
@[simp] theorem det_modified :
    (P.modified t).det = t * (P.b /ₘ (X - C P.mark)) := by
  have he := congrArg Matrix.det (P.modified_mul_diagonal t)
  simp only [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, det_matrix] at he
  apply (monic_X_sub_C P.mark).isRegular.left
  change (X - C P.mark) * _ = (X - C P.mark) * _
  rw [mul_comm _ (P.modified t).det, he, mul_left_comm (X - C P.mark),
    mul_divByMonic_eq_iff_isRoot.mpr P.root]

/-- If the norm has regular derivative at the marked root then the
kernel of the old matrix there is exactly the first line. -/
theorem mulVec_at_mark_eq_zero_iff (h : P.b.derivative.eval P.mark ∈ R⁰) (v : Fin 2 → R) :
    (evalRingHom P.mark).mapMatrix P.matrix *ᵥ v = 0 ↔ v 1 = 0 := by
  have he := P.modified_mul_diagonal 1
  rw [show diagonal (![1,1] : Fin 2 → R[X]) = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> simp, one_mul] at he
  have hu : ((evalRingHom P.mark).mapMatrix (P.modified 1)).det ∈ R⁰ := by
    rw [← RingHom.map_det, det_modified, one_mul, coe_evalRingHom,
      eval_divByMonic_X_sub_C_self]
    exact h
  rw [← he, map_mul, ← mulVec_mulVec, ← mulVec_zero ((evalRingHom P.mark).mapMatrix
    (P.modified 1)), (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors hu).eq_iff]
  simp [funext_iff, Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end QPainleve.ToricQConnection.Quadratic.Data
