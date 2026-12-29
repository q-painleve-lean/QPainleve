/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Order.Filter.Finite

/-! # Eventual bounds on finite covers -/

public section

namespace Filter

/-- A finite cover permits one uniform eventual bound. -/
theorem eventually_forall_of_finset_cover {α β ι : Type*}
    {l : Filter α} {P : α → β → Prop} (t : Finset ι) (U : ι → Set β)
    (ht : ∀ b, ∃ i ∈ t, b ∈ U i)
    (h : ∀ i ∈ t, ∀ᶠ a in l, ∀ b ∈ U i, P a b) :
    ∀ᶠ a in l, ∀ b, P a b := by
  filter_upwards [(eventually_all_finset t).mpr h] with a ha b
  obtain ⟨i, hi, hb⟩ := ht b
  exact ha i hi b hb

end Filter
