/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Coprimality of pairs and complementary products
-/

public section

open Finset

/-- Each member of a pairwise coprime family is coprime to the product of the
other members in the finite set. -/
theorem Set.Pairwise.isCoprime_prod_erase {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {s : Finset ι} {f : ι → R}
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (f i) (f j))) :
    ∀ i ∈ s, IsCoprime (f i) (∏ j ∈ s.erase i, f j) := by
  rw [← Finset.pairwise_subtype_iff_pairwise_finset', pairwise_coprime_iff_coprime_prod] at hc
  simpa only [sdiff_singleton_eq_erase] using hc

/-- When two is not a unit, a coprime pair cannot belong to twice the product module. -/
theorem IsCoprime.not_even_prod {R : Type*} [CommSemiring R] {a b : R} (h : IsCoprime a b)
    (h₂ : ¬ IsUnit (2 : R)) : ¬ Even (a, b) := by
  rintro ⟨⟨x, y⟩, he⟩
  exact h₂ (h.isUnit_of_dvd' (even_iff_two_dvd.mp ⟨x, congrArg Prod.fst he⟩)
    (even_iff_two_dvd.mp ⟨y, congrArg Prod.snd he⟩))
