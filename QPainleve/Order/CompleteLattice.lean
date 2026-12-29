/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic

/-!
# Intersections and joins of indexed families
-/

public section

/-- Componentwise maxima give intersections for arbitrary decreasing families. -/
theorem iInf_inf_iInf_eq_iInf_max_of_antitone {ι α β : Type*} [LinearOrder α]
    [CompleteLattice β] {P : ι → α → β} (ha : ∀ i, Antitone (P i)) (l r : ι → α) :
    (⨅ i, P i (l i)) ⊓ (⨅ i, P i (r i)) = ⨅ i, P i (max (l i) (r i)) := by
  rw [← iInf_inf_eq]
  exact iInf_congr fun i ↦ ((ha i).map_sup (l i) (r i)).symm

/-- Increasing just one member adjoins its new value to the old supremum. -/
theorem QPainleve.iSup_eq_sup_of_eq_off {ι : Sort*} {L : Type*} [CompleteLattice L]
    {A B : ι → L} (j : ι) (h : A j ≤ B j)
    (he : ∀ i, i ≠ j → B i = A i) : (⨆ i, B i) = (⨆ i, A i) ⊔ B j := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (iSup_mono ?_) (le_iSup B j))
  · by_cases hij : i = j
    · exact hij ▸ le_sup_right
    · exact (he i hij).le.trans ((le_iSup A i).trans le_sup_left)
  · intro i
    by_cases hij : i = j
    · exact hij ▸ h
    · exact (he i hij).ge
