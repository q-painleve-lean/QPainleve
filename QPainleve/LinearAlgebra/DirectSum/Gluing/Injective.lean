/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Basic
import TauCeti.Algebra.DirectSum.LinearMap

/-!
# Injectivity in an ordered gluing

When the edges go strictly forward and no two share their source or their
target, a nonzero combination of edge relations has a nonzero component at
each extreme of its support, provided the endpoint maps are injective.
Thus no vertex is collapsed in the quotient. One extreme already suffices
for injectivity of the boundary itself.
-/

public noncomputable section

open scoped DirectSum
open LinearMap

namespace DirectSum

variable {R : Type*} [Ring R] {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

local notation "δ" => gluingBoundary H s t l r

/-- Reversing all edges changes the sign of the boundary. -/
theorem gluingBoundary_flip : gluingBoundary H t s r l = -(δ) := by
  apply DirectSum.linearMap_ext R
  intro e
  apply LinearMap.ext
  intro x
  rw [comp_apply, comp_apply, LinearMap.neg_apply, gluingBoundary_lof, gluingBoundary_lof,
    neg_sub]

/-- At a source with no incoming edge in the support, the boundary has only
the outgoing contribution if no other edge shares that source. -/
theorem gluingBoundary_apply_source (hs : Function.Injective s) (z : ⨁ e, K e) {e : E}
    (he : z e ≠ 0) (ht : ∀ j, z j ≠ 0 → s e ≠ t j) :
    (δ) z (s e) = l e (z e) := by
  classical
  change ((component R V H (s e)).comp (δ)) z = _
  rw [directSum_apply_eq_sum_support, Finset.sum_eq_single_of_mem e
    (DFinsupp.mem_support_iff.mpr he)]
  · rw [comp_apply, gluingBoundary_lof, map_sub, component.lof_self]
    change _ - (of H (t e) _ : ⨁ i, H i) (s e) = _
    rw [of_eq_of_ne _ _ _ (ht e he), sub_zero]
  · intro j hj hje
    rw [comp_apply, gluingBoundary_lof, map_sub]
    change (of H (s j) _ : ⨁ i, H i) (s e) - (of H (t j) _ : ⨁ i, H i) (s e) = _
    rw [of_eq_of_ne _ _ _ (hs.ne hje.symm),
      of_eq_of_ne _ _ _ (ht j (DFinsupp.mem_support_iff.mp hj)), sub_self]

section Ordered

variable [LinearOrder V] (hst : ∀ e, s e < t e) (hs : Function.Injective s)
    (hl : ∀ e, Function.Injective (l e))

include hst hs hl

/-- Every edge in the support has a nonzero boundary component weakly to the
left of its source. -/
theorem exists_gluingBoundary_ne_zero_le (z : ⨁ e, K e) {e : E} (he : z e ≠ 0) :
    ∃ i ≤ s e, (δ) z i ≠ 0 := by
  classical
  have he' : e ∈ DFinsupp.support z := DFinsupp.mem_support_iff.mpr he
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ s ⟨e, he'⟩
  have hz := DFinsupp.mem_support_iff.mp hj
  refine ⟨s j, hjmin e he', ?_⟩
  rw [gluingBoundary_apply_source H s t l r hs z hz
    (fun k hk ↦ ((hjmin k (DFinsupp.mem_support_iff.mpr hk)).trans_lt (hst k)).ne)]
  exact (map_ne_zero_iff _ (hl j)).mpr hz

/-- Injectivity of just the source maps suffices for the boundary. -/
theorem gluingBoundary_injective : Function.Injective (δ) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro z hz
  apply DirectSum.ext
  intro e
  by_contra he
  obtain ⟨i, _, hi⟩ := exists_gluingBoundary_ne_zero_le H s t l r hst hs hl z (e := e) he
  exact hi (by rw [hz]; rfl)

/-- With both endpoint families injective, each vertex embeds in the gluing. -/
theorem Gluing.vertex_injective (ht : Function.Injective t) (hr : ∀ e, Function.Injective (r e))
    (i : V) : Function.Injective (Gluing.vertex H s t l r i) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro x hx
  obtain ⟨z, hz⟩ := (vertex_eq_zero_iff H s t l r i x).mp hx
  have hz₀ : z = 0 := by
    apply DirectSum.ext
    intro e
    by_contra he
    obtain ⟨a, ha, hza⟩ := exists_gluingBoundary_ne_zero_le H s t l r hst hs hl z (e := e) he
    have hright : ∃ b, t e ≤ b ∧ gluingBoundary H t s r l z b ≠ 0 := by
      let : LinearOrder V := inferInstanceAs (LinearOrder Vᵒᵈ)
      exact exists_gluingBoundary_ne_zero_le H t s r l (fun j ↦ hst j) ht hr z he
    obtain ⟨b, hb, hzb⟩ := hright
    have hai : a = i := by
      by_contra hne
      exact hza (by rw [hz, lof_eq_of, of_eq_of_ne _ _ _ hne])
    have hbi : b = i := by
      by_contra hne
      apply hzb
      rw [gluingBoundary_flip, LinearMap.neg_apply, hz, DFinsupp.neg_apply, lof_eq_of,
        of_eq_of_ne _ _ _ hne, neg_zero]
    exact (ha.trans_lt ((hst e).trans_le hb)).ne (hai.trans hbi.symm)
  rw [hz₀, map_zero] at hz
  exact of_injective i (show of H i x = of H i 0 by rw [map_zero]; exact hz.symm)

end Ordered

end DirectSum
