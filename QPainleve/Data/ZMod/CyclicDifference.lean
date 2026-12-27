/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Ring.Periodic

/-!
# First differences on a finite cyclic group

The first difference of a cyclic sequence sums to zero.
Only constant sequences have zero first difference everywhere.
-/

public section

variable {n : ℕ} [NeZero n]

namespace ZMod

/-- A function on a cyclic group invariant under a one-step shift is constant. -/
theorem eq_zero_index_of_add_one {A : Type*} (a : ZMod n → A)
    (ha : ∀ i, a (i + 1) = a i) (i : ZMod n) : a i = a 0 := by
  have h : Function.Periodic a 1 := ha
  simpa only [mul_one, ZMod.natCast_zmod_val] using h.nat_mul_eq i.val

/-- First differences along a cycle sum to zero. -/
theorem sum_sub_prev {A : Type*} [AddCommGroup A] (a : ZMod n → A) :
    ∑ i, (a i - a (i - 1)) = 0 := by
  have h : ∑ i : ZMod n, a (i - 1) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) a
  rw [Finset.sum_sub_distrib, h, sub_self]

end ZMod
