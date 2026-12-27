/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Image

/-! # Ranges of maps from a subsingleton -/

public section

/-- To check the range inclusion it suffices to evaluate at the unique point. -/
theorem Set.range_subset_iff_of_subsingleton {α β : Type*} [Subsingleton α]
    (f : α → β) (x : α) (s : Set β) : Set.range f ⊆ s ↔ f x ∈ s := by
  have : Nonempty α := ⟨x⟩
  rw [Set.range_eq_singleton (fun y ↦ congrArg f (Subsingleton.elim y x)),
    Set.singleton_subset_iff]
