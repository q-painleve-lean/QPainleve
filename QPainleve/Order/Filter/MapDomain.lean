/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Order.Filter.TendstoCofinite
import Mathlib.Data.Fintype.BigOperators

/-! # Summing a finite family by groups of labels -/

public section

namespace Filter.TendstoCofinite

variable {α β ι M : Type*} [Finite α] [Finite ι] {J : ι → Type*} [∀ i, Fintype (J i)]
  [AddCommMonoid M] (s : α → β) (r : ι → β) (e : (Σ i, J i) ≃ α)
  (he : ∀ i j, s (e ⟨i, j⟩) = r i)

include he in
/-- Pushforward of a sum from a sigma type. The groups need not have
distinct labels and the family need not exhaust the target. -/
theorem mapDomain_eq_mapDomain_sum_of_sigmaEquiv (v : α → M) :
    mapDomain s v = mapDomain r (fun i ↦ ∑ j, v (e ⟨i, j⟩)) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  ext b
  rw [mapDomain_eq_sum_filter, mapDomain_eq_sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← e.sum_comp, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : r i = b <;> simp [he, h]

/-- A nonnegative family vanishes if its sums over fibers do.
There is no finiteness assumption on the target. -/
theorem mapDomain_eq_zero_iff_of_nonneg {A B G : Type*} [AddCommMonoid G] [PartialOrder G]
    [IsOrderedAddMonoid G] (f : A → B) [TendstoCofinite f] {g : A → G} (hg : 0 ≤ g) :
    mapDomain f g = 0 ↔ g = 0 := by
  constructor
  · intro h
    funext a
    have hz := congrFun h (f a)
    rw [mapDomain_apply] at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hg i)).mp hz a (by simp)
  · rintro rfl
    ext b
    simp

end Filter.TendstoCofinite
