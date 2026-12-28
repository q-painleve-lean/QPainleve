/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring

/-!
# The resultant against a linear form

The first row of the Sylvester matrix has at most two nonzero entries.
Expanding there computes homogeneous evaluation without dividing by the leading coefficient.
-/

public noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] (f : R[X]) (u v : R)

private theorem resultant_linear_succ (m : ℕ) :
    resultant f (C u * X + C v) (m + 1) 1 =
      v * resultant f.divX (C u * X + C v) m 1 + f.coeff 0 * (-u) ^ (m + 1) := by
  let A := sylvester f (C u * X + C v) (m + 1) 1
  have he : A.submatrix Fin.succ Fin.succ = sylvester f.divX (C u * X + C v) m 1 := by
    ext i j
    induction j using Fin.lastCases with
    | last =>
      unfold A
      rw [Matrix.submatrix_apply, Fin.succ_last,
        sylvester_apply_of_le _ _ _ (Fin.last (m + 1)) le_rfl,
        sylvester_apply_of_le _ _ _ (Fin.last m) le_rfl]
      simp [coeff_divX, Nat.le_of_lt_succ i.isLt]
    | cast j =>
      unfold A
      rw [Matrix.submatrix_apply, ← Fin.castSucc_succ,
        sylvester_apply_of_lt _ _ _ j.succ.castSucc j.succ.isLt,
        sylvester_apply_of_lt _ _ _ j.castSucc j.isLt]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
  have ht : (A.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    unfold A
    rw [Matrix.submatrix_apply, sylvester_apply_of_lt _ _ _ j.castSucc j.isLt,
      Fin.val_succ, Fin.val_castSucc, ite_eq_right (by omega)]
  have hd : (A.submatrix Fin.succ Fin.castSucc).det = u ^ (m + 1) := by
    rw [Matrix.det_of_isUpperTriangular ht]
    have ha (j : Fin (m + 1)) : A j.succ j.castSucc = u := by
      unfold A
      rw [sylvester_apply_of_lt _ _ _ j.castSucc j.isLt]
      simp
    simp [ha]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc, Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Fin.castSucc_zero, Fin.succAbove_zero, he, Fin.succAbove_last, hd,
      show A 0 (Fin.last _) = f.coeff 0 by
        unfold A
        rw [sylvester_apply_of_le _ _ _ _ le_rfl]
        simp]
    have hz : A 0 0 = v := by
      unfold A
      rw [← Fin.castSucc_zero, sylvester_apply_of_lt _ _ _ (Fin.castSucc 0) (by simp)]
      simp
    rw [hz, Fin.val_zero, pow_zero, one_mul, Fin.val_last, neg_eq_neg_one_mul u, mul_pow]
    unfold resultant
    ring
  · intro j _ hj
    have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    unfold A
    rw [sylvester_apply_of_lt _ _ _ j.castSucc j.isLt]
    simp [hj']
  · simp

/-- Homogeneous evaluation against a linear form at formal degrees `m` and one.
The coefficient of index `i` is weighted by `(-u)^(m-i) v^i` even if either degree drops. -/
theorem resultant_C_mul_X_add_C_right (m : ℕ) :
    resultant f (C u * X + C v) m 1 =
      ∑ i ∈ Finset.range (m + 1), f.coeff i * (-u) ^ (m - i) * v ^ i := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [resultant_linear_succ, Finset.sum_range_succ', ih, Finset.mul_sum]
    simp only [coeff_divX, Nat.succ_sub_succ_eq_sub, tsub_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ]
    ring

end Polynomial
