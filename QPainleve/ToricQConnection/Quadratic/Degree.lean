/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Quadratic.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Degree and endpoint spectra of the quadratic matrix

The determinant of the leading matrix is the quartic coefficient of
the norm, even when the expected degrees drop on specialization.
-/

public noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.Quadratic.Data

variable {R : Type*} [CommRing R] (P : Data R) (ha : P.a.natDegree ≤ 2) (hb : P.b.natDegree ≤ 4)

include ha

/-- Degree bound for the first diagonal entry. -/
theorem natDegree_diagonalEntry : P.diagonalEntry.natDegree ≤ 2 := by
  nontriviality R
  rw [diagonalEntry_def]
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ ha
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (by simp)) (by simp)

include hb

/-- The first monic division gives a polynomial of degree at most three. -/
theorem natDegree_quotient : P.quotient.natDegree ≤ 3 := by
  nontriviality R
  rw [quotient_def, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  apply Nat.sub_le_iff_le_add.mpr
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) hb
  · rw [← map_pow, natDegree_C]
    decide
  · exact (natDegree_mul_C_le _ _).trans (ha.trans (by decide))

/-- The second monic division brings the upper-right entry back to degree two. -/
theorem natDegree_upper : P.upper.natDegree ≤ 2 := by
  nontriviality R
  rw [upper_def, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  apply Nat.sub_le_iff_le_add.mpr
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_))
    (P.natDegree_quotient ha hb)
  rw [natDegree_C]
  exact max_le (by decide) ((P.natDegree_diagonalEntry ha).trans (by decide))

/-- Every entry has degree at most two. -/
theorem natDegree_matrix (i j : Fin 2) : (P.matrix i j).natDegree ≤ 2 := by
  nontriviality R
  rw [matrix_def]
  fin_cases i <;> fin_cases j
  · exact P.natDegree_diagonalEntry ha
  · exact P.natDegree_upper ha hb
  · change ((X - C P.mark) * (X - C P.ξ)).natDegree ≤ 2
    exact natDegree_mul_le.trans (by simp)
  · change (C (P.w : R) - C P.correction * (X - C P.ξ)).natDegree ≤ 2
    exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

/-- The determinant of the quadratic coefficient is the quartic norm coefficient. -/
@[simp] theorem det_quadratic :
    (P.matrix.map (fun f ↦ f.coeff 2)).det = P.b.coeff 4 := by
  have he := Matrix.coeff_det_sum_eq_of_natDegree_le P.matrix (fun _ ↦ 2) (P.natDegree_matrix ha hb)
  rw [P.det_matrix, Fin.sum_univ_two] at he
  exact he.symm

/-- Characteristic polynomial at infinity, without a distinctness condition. -/
@[simp] theorem charpoly_quadratic :
    (P.matrix.map (fun f ↦ f.coeff 2)).charpoly =
      X ^ 2 + C (P.a.coeff 2) * X + C (P.b.coeff 4) := by
  nontriviality R
  have ht := congrArg (fun f : R[X] ↦ f.coeff 2) P.trace_matrix
  simp only [Matrix.trace_fin_two, coeff_add, coeff_neg] at ht
  rw [Matrix.charpoly_fin_two, P.det_quadratic ha hb, Matrix.trace_fin_two,
    Matrix.map_apply, Matrix.map_apply, ht, map_neg, neg_mul, sub_neg_eq_add]

omit ha hb in
/-- Characteristic polynomial of every finite fibre, including zero. -/
@[simp] theorem charpoly_eval (x : R) :
    (P.matrix.map (eval x)).charpoly =
      X ^ 2 + C (P.a.eval x) * X + C (P.b.eval x) := by
  nontriviality R
  change ((evalRingHom x).mapMatrix P.matrix).charpoly = _
  rw [Matrix.charpoly_fin_two, ← RingHom.map_det, RingHom.mapMatrix_apply,
    ← AddMonoidHom.map_trace, trace_matrix,
    det_matrix, map_neg, map_neg, neg_mul, sub_neg_eq_add]
  rfl

end QPainleve.ToricQConnection.Quadratic.Data
