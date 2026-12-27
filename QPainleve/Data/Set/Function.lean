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

/-- Transport the difference bijection across the inverse of an equivalence. -/
theorem BijOn.symm_sub_of_sub {α : Type*} [Sub α] {e : α ≃ α} {s t u : Set α}
    (he : BijOn e s t) (hf : BijOn (fun x ↦ x - e x) s u) :
    BijOn (fun y ↦ e.symm y - y) t u :=
  (hf.comp he.equiv_symm).congr fun y _ ↦ by simp

/-- Solutions to the same equation in nested domains coincide. Targets may differ. -/
theorem BijOn.eq_of_antitone {ι α β : Type*} [LinearOrder ι]
    {L : ι → Set α} {f : α → β} {c d : ι} {U V : Set β}
    (hc : BijOn f (L c) U) (hd : BijOn f (L d) V) (hL : Antitone L)
    {x y : α} (hx : x ∈ L c) (hy : y ∈ L d) (he : f x = f y) :
    x = y := by
  rcases le_total c d with h | h
  · exact hc.injOn hx (hL h hy) he
  · exact hd.injOn (hL h hx) hy he

end Set
