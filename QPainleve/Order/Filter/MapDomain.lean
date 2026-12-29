/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Order.Filter.TendstoCofinite
import QPainleve.LinearAlgebra.Finsupp.TendstoCofinite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Summing a family with finite fibers by groups of labels -/

public section

open Filter Filter.TendstoCofinite

namespace QPainleve

variable {α β ι M : Type*} {J : ι → Type*} [∀ i, Fintype (J i)]
  [AddCommMonoid M] (s : α → β) (r : ι → β) [TendstoCofinite s] [TendstoCofinite r]
  (e : (Σ i, J i) ≃ α)
  (he : ∀ i j, s (e ⟨i, j⟩) = r i)

include he in
/-- Pushforward of a sum from a sigma type. The groups need not have
distinct labels and the family need not exhaust the target. -/
theorem mapDomain_eq_mapDomain_sum_of_sigmaEquiv (v : α → M) :
    mapDomain s v = mapDomain r (fun i ↦ ∑ j, v (e ⟨i, j⟩)) := by
  funext b
  rw [mapDomain_apply, mapDomain_apply,
    ← Finset.sum_sigma _ (fun i ↦ (Finset.univ : Finset (J i))) (fun p ↦ v (e p))]
  symm
  apply Finset.sum_equiv e
  · rintro ⟨i, j⟩
    simp [he]
  · intro p _
    rfl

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
    exact mapDomain_zero f

end QPainleve
