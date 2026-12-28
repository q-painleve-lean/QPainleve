/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.Interval.Set.LinearOrder

/-! # A gap as the complement of closed tails -/

public section

open Set

/-- Two closed tails and the open interval between them partition a linear order. -/
theorem Set.isCompl_Ici_union_Iic {α : Type*} [LinearOrder α] (p q : α) :
    IsCompl (Ici p ∪ Iic q) (Ioo q p) := by
  rw [← Ioi_inter_Iio, inter_comm, ← compl_Ici, ← compl_Iic, ← compl_union]
  exact isCompl_compl
