/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Order.Group.Action

/-! # Decreasing powers of an ordered action -/

public section

/-- If an element acts by decreasing a point, each successive power does too. -/
theorem pow_succ_smul_le_pow_smul {G α : Type*} [Monoid G] [Preorder α] [MulAction G α]
    [CovariantClass G α HSMul.hSMul LE.le] {g : G} {a : α} (h : g • a ≤ a) (i : ℕ) :
    g ^ (i + 1) • a ≤ g ^ i • a := by
  rw [pow_succ, mul_smul]
  exact smul_mono_right _ h
