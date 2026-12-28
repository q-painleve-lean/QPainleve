/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Opposite integer tails with finite overlap -/

public section

open Set

/-- Two nonempty opposite tails of integers with finite overlap have
actual endpoints, even if the overlap is empty. -/
theorem IsUpperSet.exists_endpoints_of_finite_inter {s t : Set ℤ} (hs : IsUpperSet s)
    (ht : IsLowerSet t) (h : (s ∩ t).Finite) (h₁ : s.Nonempty) (h₂ : t.Nonempty) :
    ∃ p q, s = Ici p ∧ t = Iic q := by
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra! h'
    exact ht.not_bddBelow h₂ ((h.subset (show t ⊆ s ∩ t from
      fun j hj ↦ ⟨h' j, hj⟩)).bddBelow)
  obtain ⟨j, hj⟩ : ∃ j, j ∉ t := by
    by_contra! h'
    exact hs.not_bddAbove h₁ ((h.subset (show s ⊆ s ∩ t from
      fun k hk ↦ ⟨hk, h' k⟩)).bddAbove)
  have hlo : BddBelow s := ⟨i, fun _ hx ↦ le_of_not_ge fun hxi ↦ hi (hs hxi hx)⟩
  have hhi : BddAbove t := ⟨j, fun _ hx ↦ le_of_not_ge fun hjx ↦ hj (ht hjx hx)⟩
  exact ⟨sInf s, sSup t, Subset.antisymm (fun _ hx ↦ csInf_le hlo hx)
    (hs.Ici_subset (Int.csInf_mem h₁ hlo)), Subset.antisymm (fun _ hx ↦ le_csSup hhi hx)
    (ht.Iic_subset (Int.csSup_mem h₂ hhi))⟩
