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
