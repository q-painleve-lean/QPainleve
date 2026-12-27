/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.Function

/-!
# Injectivity and bijectivity on sets

Injectivity over the complement of a set reduces fiberwise equality to fibers over that set.
Coordinatewise bijections identify dependent products of sets.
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

/-- Maps injective on two nested domains have compatible solutions. -/
theorem InjOn.eq_of_antitone {ι α β : Type*} [LinearOrder ι]
    {L : ι → Set α} {f : α → β} {c d : ι}
    (hc : InjOn f (L c)) (hd : InjOn f (L d)) (hL : Antitone L)
    {x y : α} (hx : x ∈ L c) (hy : y ∈ L d) (he : f x = f y) :
    x = y := by
  rcases le_total c d with h | h
  · exact hc hx (hL h hy) he
  · exact hd (hL h hx) hy he

end Set

/-- Coordinatewise equivalences identifying prescribed subsets on a set
of indices identify the corresponding dependent products of sets. -/
theorem Equiv.bijOn_piCongrRight {ι : Type*} {V W : ι → Type*} (e : ∀ i, V i ≃ W i)
    (s : Set ι) (p : ∀ i, Set (V i)) (q : ∀ i, Set (W i))
    (h : ∀ i ∈ s, Set.BijOn (e i) (p i) (q i)) :
    Set.BijOn (Equiv.piCongrRight e) (s.pi p) (s.pi q) := by
  rw [← Equiv.image_eq_iff_bijOn]
  change Pi.map (fun i ↦ ⇑(e i)) '' s.pi p = _
  rw [Set.piMap_image_pi (fun i _ ↦ (e i).surjective)]
  exact Set.pi_congr rfl fun i hi ↦ ((e i).image_eq_iff_bijOn).mpr (h i hi)
