/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Lattice.Image

/-! # Fibre containment along the range of a map -/

public section

/-- Containment of a fibre on the range of `i` can be tested on the composite. -/
theorem Set.setOf_preimage_singleton_inter_subset_eq_kernImage {X S Z : Type*}
    (f : X → S) (i : Z → X) {A : Set X} (h : Set.range i = A) (U : Set X) :
    {s | f ⁻¹' {s} ∩ A ⊆ U} = Set.kernImage (f ∘ i) (i ⁻¹' U) := by
  ext s
  rw [Set.mem_ofPred, ← h, ← Set.image_preimage_eq_inter_range, Set.image_subset_iff]
  rfl
