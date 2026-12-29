/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic

/-!
# Indexed infima and intersections of decreasing families
-/

public section

namespace CompleteSemilatticeInf

variable {ι : Sort*} {α : Type*} [CompleteSemilatticeInf α]

/-- An indexed infimum lies below every term, without requiring suprema. -/
theorem iInf_le (f : ι → α) (i : ι) : iInf f ≤ f i :=
  (isGLB_sInf (Set.range f)).1 (Set.mem_range_self i)

/-- Monotonicity of indexed infima requires only the infimum half of a complete lattice. -/
theorem iInf_mono {f g : ι → α} (h : ∀ i, f i ≤ g i) : iInf f ≤ iInf g := by
  apply (isGLB_sInf (Set.range g)).2
  rintro _ ⟨i, rfl⟩
  exact (iInf_le f i).trans (h i)

end CompleteSemilatticeInf

/-- Componentwise maxima give intersections for arbitrary decreasing families. -/
theorem iInf_inf_iInf_eq_iInf_max_of_antitone {ι α β : Type*} [LinearOrder α]
    [CompleteLattice β] {P : ι → α → β} (ha : ∀ i, Antitone (P i)) (l r : ι → α) :
    (⨅ i, P i (l i)) ⊓ (⨅ i, P i (r i)) = ⨅ i, P i (max (l i) (r i)) := by
  rw [← iInf_inf_eq]
  exact iInf_congr fun i ↦ ((ha i).map_sup (l i) (r i)).symm
