/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Data.ZMod.IntCast
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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

/-- Reflection subtracts the integral coordinate cutoff from the target order
after rounding the level up to the nearest multiple of `1 / m`. -/
theorem reflected_cutoff (i : ZMod m) (c : ℚ) (s : ℤ) :
    s - ⌈c - (i.val : ℚ) / m⌉ =
      ⌈(s : ℚ) - (⌈(m : ℚ) * c⌉ : ℚ) / m - ((-1 - i).val : ℚ) / m⌉ := by
  have hm : 0 < (m : ℚ) := by exact_mod_cast NeZero.pos m
  have hi : ((-1 - i).val : ℚ) = m - 1 - i.val := by exact_mod_cast ZMod.val_neg_one_sub i
  apply eq_of_forall_lt_iff
  intro l
  rw [lt_sub_comm, ← Int.le_sub_one_iff, Int.ceil_le, Int.lt_ceil, hi]
  have h := Int.ceil_le (z := (m : ℤ) * (s - l - 1) + i.val) (a := (m : ℚ) * c)
  push_cast at h ⊢
  refine Iff.trans ?_ (Iff.trans h.symm ?_)
  · field_simp
    constructor <;> intro <;> linarith
  · rw [← Int.lt_add_one_iff]
    rw [← Int.cast_lt (R := ℚ)]
    push_cast
    field_simp
    constructor <;> intro <;> linarith

end ZMod
