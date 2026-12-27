/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import QPainleve.Data.ZMod.Reflection

/-!
# Dual cyclic monomial matrices

Reverse the residue order and invert the individual weights. Each pair
of opposite arrows has product one, with no remaining Laurent power.
-/

public section

open HahnSeries TauCeti.LaurentSeries Matrix
open scoped LaurentSeries

namespace QPainleve.LaurentSeries

variable {m : ℕ} [NeZero m] {R : Type*} [CommRing R] (a : ℤ)
  (u : ZMod m → Rˣ)

/-- The inverse transpose is the reflected negative shift with reciprocal
weights. The shift need not be primitive. -/
theorem inv_transpose_cyclicMonomialMatrix :
    ((cyclicMonomialMatrix a u)ᵀ)⁻¹ =
      (cyclicMonomialMatrix (-a) (fun i ↦ (u (-1 - i))⁻¹)).submatrix
        (Equiv.subLeft (-1)) (Equiv.subLeft (-1)) := by
  apply Matrix.inv_eq_right_inv
  ext i j : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + a)]
  · rw [transpose_apply, cyclicMonomialMatrix_apply_add, submatrix_apply,
      Equiv.subLeft_apply, Equiv.subLeft_apply, cyclicMonomialMatrix_apply,
      Int.cast_neg, ← sub_eq_add_neg, sub_sub, sub_sub_cancel]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, ZMod.ediv_neg_add_val_reflect, single_mul_single,
        add_neg_cancel, Units.mul_inv, single_zero_one, Matrix.one_apply_eq]
    · simp [h]
  · intro l _ hl
    rw [transpose_apply, cyclicMonomialMatrix_apply_of_ne _ _ hl, zero_mul]
  · simp

end QPainleve.LaurentSeries
