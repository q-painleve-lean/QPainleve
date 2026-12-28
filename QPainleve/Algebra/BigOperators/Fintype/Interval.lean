/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

/-! # Counting factors in a family of height intervals -/

public section

namespace Fintype

/-- Count a labelled family of integer intervals with a fixed weight per
label. The enumeration may interleave the labels in any order. -/
theorem sum_equiv_sigma_Ico {J I A : Type*} [AddCommGroup A] [Fintype J] [Fintype I] {l u : J → ℤ}
    (e : I ≃ Σ j, Set.Ico (l j) (u j)) (h : l ≤ u) (d : J → A) :
    ∑ i, d (e i).1 = ∑ j, (u j - l j) • d j := by
  rw [Equiv.sum_comp e (fun x ↦ d x.1), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ _ : Set.Ico (l j) (u j), d j) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_Ico,
    ← natCast_zsmul, Int.card_Ico_of_le _ _ (h j)]

end Fintype
