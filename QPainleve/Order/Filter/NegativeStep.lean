/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.CompleteLattice

/-! # Restricting antitone families to decreasing arithmetic progressions -/

public section

namespace Antitone

variable {α β : Type*}

/-- An antitone family increases along a progression of nonpositive step. -/
theorem monotone_add_nsmul [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α]
    [Preorder β] {P : α → β} (ha : Antitone P) {w : α}
    (hw : w ≤ 0) (n : α) : Monotone fun t : ℕ ↦ P (n + t • w) :=
  fun _ _ h ↦ ha (add_le_add_right (nsmul_le_nsmul_left_of_nonpos hw h) n)

/-- Restricting an antitone family to any strictly decreasing arithmetic
progression in an Archimedean ordered group preserves its supremum. -/
theorem iSup_add_nsmul [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    [Archimedean α] [ConditionallyCompleteLattice β] [OrderTop β]
    {P : α → β} (ha : Antitone P) {w : α} (hw : w < 0) (n : α) :
    (⨆ t : ℕ, P (n + t • w)) = ⨆ k, P k :=
  ha.iSup_comp_tendsto_atBot
    (Filter.tendsto_atBot_add_const_left _ n (Filter.tendsto_id.atTop_nsmul_neg_const hw))

end Antitone
