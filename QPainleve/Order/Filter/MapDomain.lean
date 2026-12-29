/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Order.Filter.TendstoCofinite
import QPainleve.LinearAlgebra.Finsupp.TendstoCofinite

/-! # Summing a family with finite fibers by groups of labels -/

public section

open Filter Filter.TendstoCofinite

namespace QPainleve

variable {α β ι M : Type*} {J : ι → Type*} [∀ i, Fintype (J i)]
  [AddCommMonoid M] (s : α → β) (r : ι → β) [TendstoCofinite s] [TendstoCofinite r]
  (e : (Σ i, J i) ↪ α)
  (he : ∀ i j, s (e ⟨i, j⟩) = r i)

include he in
/-- Pushforward of a sum from a sigma type. The groups need not have
distinct labels and the family need not exhaust the target. -/
theorem mapDomain_eq_mapDomain_sum_of_sigmaEmbedding (v : α → M)
    (hzero : ∀ a ∉ Set.range e, v a = 0) :
    mapDomain s v = mapDomain r (fun i ↦ ∑ j, v (e ⟨i, j⟩)) := by
  funext b
  rw [mapDomain_apply, mapDomain_apply,
    ← Finset.sum_sigma _ (fun i ↦ (Finset.univ : Finset (J i))) (fun p ↦ v (e p))]
  symm
  refine Finset.sum_of_injOn e e.injective.injOn ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i, j⟩ h
    simpa [he] using h
  · intro a ha h
    apply hzero
    rintro ⟨⟨i, j⟩, rfl⟩
    exact h ⟨⟨i, j⟩, by simpa [he] using ha, rfl⟩

/-- A vanishing sum on each fiber stays zero after regrouping. For finite
source this needs no finiteness hypothesis on the fibers of the second map. -/
theorem mapDomain_comp_eq_zero_of_mapDomain_eq_zero {A B C N : Type*} [Finite A]
    [AddCommMonoid N] (f : A → B) (g : B → C) (v : A → N) (h : mapDomain f v = 0) :
    mapDomain (g ∘ f) v = 0 := by
  obtain ⟨w, rfl⟩ := (Finsupp.equivFunOnFinite (α := A) (M := N)).surjective v
  change mapDomain f (w : A → N) = 0 at h
  rw [mapDomain_coe_finsupp] at h
  have hw : w.mapDomain f = 0 := DFunLike.coe_injective h
  change mapDomain (g ∘ f) (w : A → N) = 0
  rw [mapDomain_coe_finsupp, Finsupp.mapDomain_comp, hw, Finsupp.mapDomain_zero]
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
