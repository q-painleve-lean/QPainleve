/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Data.ZMod.IntCast
import TauCeti.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Reversing the standard representatives modulo m
-/

public section

namespace ZMod

variable {m : ℕ} [NeZero m]

/-- Reflection about the ends of the interval of representatives. -/
theorem val_neg_one_sub (i : ZMod m) : ((-1 - i).val : ℤ) = m - 1 - i.val := by
  have hi := i.val_lt
  rw [val_sub (by rw [val_neg_one_eq_sub_one]; omega), val_neg_one_eq_sub_one]
  omega

/-- Reflecting the representative and reversing the translation negates the
number of turns, including for negative translations. -/
theorem ediv_neg_add_val_reflect (a : ℤ) (i : ZMod m) :
    (-a + (-1 - i).val) / (m : ℤ) = -((a + i.val) / m) := by
  have h := val_add_intCast_add_mul_ediv (-a) (-1 - i)
  rw [Int.cast_neg, ← sub_eq_add_neg, sub_sub, val_neg_one_sub, val_neg_one_sub] at h
  have h' := val_add_intCast_add_mul_ediv a i
  rw [val_neg_one_sub]
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne m))
  linear_combination h + h'

end ZMod
