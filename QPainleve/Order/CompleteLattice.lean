/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic
import TauCeti.Logic.Function.Extend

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

/-- Extending a family of exhaustive decreasing rows by the constant top row
preserves both properties, even if the indexing map is not injective. -/
theorem Function.antitone_and_iSup_eq_top_extend {ι κ α β : Type*}
    [Preorder α] [Nonempty α] [CompleteLattice β] (v : ι → κ) {P : ι → α → β}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ j, P i j = ⊤) (w : κ) :
    Antitone (Function.extend v P (fun _ _ ↦ ⊤) w) ∧
      (⨆ i, Function.extend v P (fun _ _ ↦ ⊤) w i) = ⊤ :=
  Function.extend_mem v (u := P) (v := fun _ _ ↦ ⊤)
    (S := fun _ ↦ {p | Antitone p ∧ (⨆ i, p i) = ⊤}) (fun i ↦ ⟨ha i, he i⟩)
    (fun _ ↦ ⟨fun _ _ _ ↦ le_rfl,
      top_unique (le_iSup (fun _ : α ↦ (⊤ : β)) (Classical.arbitrary α))⟩) w
