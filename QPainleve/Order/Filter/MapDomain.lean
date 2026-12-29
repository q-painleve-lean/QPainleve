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

/-- Vanishing fiber sums stay zero after regrouping when the composite
has finite fibers, even if the second map has infinite fibers. -/
theorem mapDomain_comp_eq_zero_of_mapDomain_eq_zero {A B C N : Type*} [AddCommMonoid N]
    (f : A → B) (g : B → C) [TendstoCofinite f] [TendstoCofinite (g ∘ f)]
    (v : A → N) (h : mapDomain f v = 0) : mapDomain (g ∘ f) v = 0 := by
  classical
  funext c
  let s := (finite_preimage_singleton (g ∘ f) c).toFinset
  have hm : ∀ a ∈ s, f a ∈ s.image f := fun _ ↦ Finset.mem_image_of_mem f
  rw [mapDomain_apply, ← Finset.sum_fiberwise_of_maps_to hm v]
  apply Finset.sum_eq_zero
  intro b hb
  have hbc : g b = c := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    simpa [s] using ha
  have hf : s.filter (fun a ↦ f a = b) = (finite_preimage_singleton f b).toFinset := by
    ext a
    simp only [Finset.mem_filter, s, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff, and_iff_right_iff_imp]
    exact fun ha ↦ (congrArg g ha).trans hbc
  rw [hf, ← mapDomain_apply, h]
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
