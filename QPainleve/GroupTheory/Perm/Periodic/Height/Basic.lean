/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.AddConstMap.Equiv
public import Mathlib.Algebra.Ring.Periodic

/-! # Height shifts on a periodically labelled integer line -/

public section

open Function

open scoped AddConstMap

namespace AddConstEquiv

variable {m : ℤ} {h g : ℤ → ℤ}

/-- Move each residue class independently by a multiple of the period.
With position `r - n * m` for label `r` at height `n`, this subtracts
`h r` from the height. -/
def heightShift (hh : Periodic h m) : ℤ ≃+c[m, m] ℤ where
  toFun i := i + h i * m
  map_add_const' i := by rw [hh i, add_right_comm]
  invFun i := i - h i * m
  left_inv i := by
    dsimp only
    rw [show h (i + h i * m) = h i from hh.int_mul (h i) i, add_sub_cancel_right]
  right_inv i := by
    dsimp only
    rw [show h (i - h i * m) = h i from hh.sub_int_mul_eq (h i), sub_add_cancel]

variable (hh : Periodic h m)

theorem heightShift_apply (i : ℤ) : heightShift hh i = i + h i * m := by rfl

theorem heightShift_symm_apply (i : ℤ) : (heightShift hh).symm i = i - h i * m := by rfl

theorem heightShift_symm :
    (heightShift hh).symm = heightShift (h := -h) (hh.comp Neg.neg) := by
  ext i
  simp [heightShift_apply, heightShift_symm_apply, sub_eq_add_neg]

@[simp] theorem heightShift_zero (m : ℤ) :
    heightShift (show Periodic (0 : ℤ → ℤ) m from fun _ ↦ rfl) = .refl m := by
  ext i
  simp [heightShift_apply]

@[simp] theorem heightShift_trans (hg : Periodic g m) :
    (heightShift hh).trans (heightShift hg) = heightShift (hh.add hg) := by
  ext i
  simp only [trans_apply, heightShift_apply, Pi.add_apply, add_mul, add_assoc]
  rw [show g (i + h i * m) = g i from hg.int_mul (h i) i]

theorem heightShift_position (r n : ℤ) :
    heightShift hh (r - n * m) = r - (n - h r) * m := by
  rw [heightShift_apply, show h (r - n * m) = h r from hh.sub_int_mul_eq n, sub_mul]
  omega

/-- Cut at height `k` in the shifted numbering. Within a height,
residues increase from zero through `m - 1`. -/
theorem heightShift_lt_iff {r : ℤ} (hr : r ∈ Set.Ico 0 m) (n k : ℤ) :
    heightShift hh (r - n * m) < m - k * m ↔ k + h r ≤ n := by
  rw [heightShift_position]
  constructor
  · intro ht
    by_contra! hlt
    have := mul_le_mul_of_nonneg_right (show n - h r + 1 ≤ k by omega)
      (le_trans hr.1 hr.2.le)
    rw [add_mul, one_mul] at this
    have := hr.1
    omega
  · intro hn
    have := mul_le_mul_of_nonneg_right (show k ≤ n - h r by omega) (le_trans hr.1 hr.2.le)
    have := hr.2
    omega

end AddConstEquiv
