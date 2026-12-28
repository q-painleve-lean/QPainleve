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

variable {R : Type*} [CommRing R] (P : Data R)

/-- Degree bound for the first diagonal entry. -/
theorem natDegree_diagonalEntry {n : ℕ} (ha : P.a.natDegree ≤ n) (hn : 1 ≤ n) :
    P.diagonalEntry.natDegree ≤ n := by
  nontriviality R
  rw [diagonalEntry_def]
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ ha
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (by simpa using hn)) (by simp)

/-- An upper bound on the spectral coefficients drops by one after monic division. -/
theorem natDegree_quotient {n : ℕ} (ha : P.a.natDegree ≤ n + 1) (hb : P.b.natDegree ≤ n + 1) :
    P.quotient.natDegree ≤ n := by
  nontriviality R
  rw [quotient_def, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  apply Nat.sub_le_iff_le_add.mpr
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) hb
  · rw [← map_pow, natDegree_C]
    exact Nat.zero_le _
  · exact (natDegree_mul_C_le _ _).trans ha

/-- The second monic division lowers the bound for the upper-right entry once more. -/
theorem natDegree_upper {n : ℕ} (ha : P.a.natDegree ≤ n + 1) (hb : P.b.natDegree ≤ n + 2) :
    P.upper.natDegree ≤ n := by
  nontriviality R
  rw [upper_def, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  apply Nat.sub_le_iff_le_add.mpr
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_))
    (P.natDegree_quotient (ha.trans (Nat.le_succ _)) hb)
  rw [natDegree_C]
  exact max_le (Nat.zero_le _) (P.natDegree_diagonalEntry ha (Nat.succ_pos _))

variable (ha : P.a.natDegree ≤ 2) (hb : P.b.natDegree ≤ 4)
include ha hb

/-- Every entry has degree at most two. -/
theorem natDegree_matrix (i j : Fin 2) : (P.matrix i j).natDegree ≤ 2 := by
  nontriviality R
  rw [matrix_def]
  fin_cases i <;> fin_cases j
  · exact P.natDegree_diagonalEntry ha (by decide)
  · exact P.natDegree_upper (n := 2) (ha.trans (by decide)) hb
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
  have ht := AddMonoidHom.map_trace (lcoeff R 2) P.matrix
  rw [P.trace_matrix, map_neg] at ht
  rw [Matrix.charpoly_fin_two, P.det_quadratic ha hb]
  erw [← ht, map_neg, neg_mul, sub_neg_eq_add]
  rfl

omit ha hb in
/-- The characteristic polynomial over the whole base is the spectral equation. -/
@[simp] theorem charpoly_matrix :
    P.matrix.charpoly = X ^ 2 + C P.a * X + C P.b := by
  nontriviality R
  rw [Matrix.charpoly_fin_two, trace_matrix, det_matrix, map_neg, neg_mul, sub_neg_eq_add]

omit ha hb in
/-- Arbitrary scalar extension of the matrix carries the entire characteristic polynomial. -/
theorem charpoly_map {S : Type*} [CommRing S] (φ : R[X] →+* S) :
    (P.matrix.map φ).charpoly = X ^ 2 + C (φ P.a) * X + C (φ P.b) := by
  rw [Matrix.charpoly_map, P.charpoly_matrix]
  simp

omit ha hb in
/-- Characteristic polynomial of every finite fibre, including zero. -/
@[simp] theorem charpoly_eval (x : R) :
    (P.matrix.map (eval x)).charpoly =
      X ^ 2 + C (P.a.eval x) * X + C (P.b.eval x) :=
  P.charpoly_map (evalRingHom x)

end QPainleve.ToricQConnection.Quadratic.Data
