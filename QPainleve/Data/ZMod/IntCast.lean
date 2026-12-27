/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.IntCast
import Mathlib.Algebra.Order.Floor.BigOperators
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Successive carries of signed translations
-/

public section

/-- Two consecutive translations contribute the carry of their sum. -/
theorem ZMod.ediv_add_val_add_ediv {m : ℕ} [NeZero m] (a h : ℤ) (i : ZMod m) :
    (a + (i + h).val) / (m : ℤ) + (h + i.val) / m = (h + a + i.val) / m := by
  rw [← Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]
  congr 1
  linear_combination ZMod.val_add_intCast_add_mul_ediv h i

/-- Translating every residue by the same signed integer produces that integer
as the total signed number of wraps around the cycle. -/
theorem ZMod.sum_add_val_ediv {m : ℕ} [NeZero m] (a : ℤ) :
    ∑ i : ZMod m, (a + i.val) / (m : ℤ) = a := by
  rw [ZMod.sum_val_eq_sum_range (fun i ↦ (a + i) / (m : ℤ))]
  exact Int.sum_range_add_ediv a (NeZero.pos m)
