/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Function

/-!
# Equality on fibers

Injectivity over the complement of a set reduces fiberwise equality to fibers over that set.
-/

public section

namespace Set

/-- If `f` is injective over the complement of `s`, constancy of `g` on a fiber of `f`
only needs to be checked when that fiber lies over `s`. -/
theorem InjOn.eq_of_apply_eq_of_mem_imp {α β : Type*} {γ : Sort*} {f : α → β} {s : Set β}
    (hf : InjOn f (f ⁻¹' sᶜ)) (g : α → γ) {x y : α} (hxy : f x = f y)
    (hs : f x ∈ s → g x = g y) : g x = g y := by
  by_cases hx : f x ∈ s
  · exact hs hx
  · exact congrArg g (hf hx (show f y ∉ s from hxy ▸ hx) hxy)

/-- Bijections with the same map on two nested domains agree over the
intersection of their targets. -/
theorem BijOn.inter_of_subset_or_subset {α β : Type*} {f : α → β} {s t : Set α} {u v : Set β}
    (hs : BijOn f s u) (ht : BijOn f t v) (h : s ⊆ t ∨ t ⊆ s) :
    BijOn f (s ∩ t) (u ∩ v) := by
  apply hs.inter ht
  rcases h with h | h
  · rw [union_eq_right.mpr h]
    exact ht.injOn
  · rw [union_eq_left.mpr h]
    exact hs.injOn

end Set
