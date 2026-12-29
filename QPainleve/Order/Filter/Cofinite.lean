/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.Filter.Cofinite

/-! # Reindexing the cofinite filter -/

public section

namespace Filter

/-- Reindexing by an equivalence preserves and reflects a property holding
outside a finite set. -/
theorem eventually_cofinite_equiv_iff {α β : Type*} (p : β → Prop) (e : α ≃ β) :
    (∀ᶠ i in cofinite, p (e i)) ↔ ∀ᶠ j in cofinite, p j := by
  have he : map e cofinite = cofinite :=
    le_antisymm e.injective.tendsto_cofinite e.surjective.le_map_cofinite
  exact (eventually_map (P := p) (m := e)).symm.trans (by rw [he])

end Filter
