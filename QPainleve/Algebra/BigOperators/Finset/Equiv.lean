/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Sums of differences along a permutation -/

public section

/-- Differences along any permutation of a finite set telescope. -/
theorem Equiv.sum_sub_comp_eq_zero {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (e : ι ≃ ι) (f : ι → A) : ∑ i, (f i - f (e i)) = 0 := by
  rw [Finset.sum_sub_distrib, e.sum_comp, sub_self]
