/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.BooleanAlgebra.Set

/-! # Interval complements in a linear order -/

public section

open Set

/-- The gap between two closed tails is the opposite open interval. -/
theorem Set.isCompl_Ici_union_Iic {α : Type*} [LinearOrder α] (p q : α) :
    IsCompl (Ici p ∪ Iic q) (Ioo q p) := by
  rw [← Ioi_inter_Iio, inter_comm, ← compl_Ici, ← compl_Iic, ← compl_union]
  exact isCompl_compl
