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
open _root_.DirectSum

namespace QPainleve.DirectSum

variable {R : Type*} [Ring R] {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

local notation "δ" => gluingBoundary H s t l r

/-- Reversing all edges changes the sign of the boundary. -/
theorem gluingBoundary_flip : gluingBoundary H t s r l = -(δ) := by
  apply _root_.DirectSum.linearMap_ext R
  intro e
  apply LinearMap.ext
  intro x
  rw [comp_apply, comp_apply, LinearMap.neg_apply, gluingBoundary_lof, gluingBoundary_lof,
    neg_sub]

/-- At a source with no incoming edge in the support, the boundary has only
the outgoing contribution if no other edge shares that source. -/
theorem gluingBoundary_apply_source (hs : Function.Injective s) (z : ⨁ e, K e) {e : E}
    (ht : ∀ j, z j ≠ 0 → s e ≠ t j) :
    (δ) z (s e) = l e (z e) := by
  classical
  change ((component R V H (s e)).comp (δ)) z = _
  rw [directSum_apply_eq_sum_support, Finset.sum_eq_single e]
  · rw [comp_apply, gluingBoundary_lof, map_sub, component.lof_self]
    change _ - (of H (t e) _ : ⨁ i, H i) (s e) = _
    by_cases he : z e = 0
    · simp [he]
    rw [of_eq_of_ne _ _ _ (ht e he), sub_zero]
  · intro j hj hje
    rw [comp_apply, gluingBoundary_lof, map_sub]
    change (of H (s j) _ : ⨁ i, H i) (s e) - (of H (t j) _ : ⨁ i, H i) (s e) = _
    rw [of_eq_of_ne _ _ _ (hs.ne hje.symm),
      of_eq_of_ne _ _ _ (ht j (DFinsupp.mem_support_iff.mp hj)), sub_self]
  · intro he
    simp [show z e = 0 by simpa using he]

section Ordered

variable [LinearOrder V] (hst : ∀ e, s e < t e) (hs : Function.Injective s)

include hst hs

/-- Injectivity up to the source of a supported edge forces a nonzero boundary
component weakly to its left. -/
theorem exists_gluingBoundary_ne_zero_le (z : ⨁ e, K e) {e : E} (he : z e ≠ 0)
    (hl : ∀ j, s j ≤ s e → Function.Injective (l j)) :
    ∃ i ≤ s e, (δ) z i ≠ 0 := by
  classical
  have he' : e ∈ DFinsupp.support z := DFinsupp.mem_support_iff.mpr he
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image _ s ⟨e, he'⟩
  have hz := DFinsupp.mem_support_iff.mp hj
  refine ⟨s j, hjmin e he', ?_⟩
  rw [gluingBoundary_apply_source H s t l r hs z (e := j)
    (fun k hk ↦ ((hjmin k (DFinsupp.mem_support_iff.mpr hk)).trans_lt (hst k)).ne)]
  exact (map_ne_zero_iff _ (hl j (hjmin e he'))).mpr hz

/-- Injectivity of just the source maps suffices for the boundary. -/
theorem gluingBoundary_injective (hl : ∀ e, Function.Injective (l e)) : Function.Injective (δ) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro z hz
  apply _root_.DirectSum.ext
  intro e
  by_contra he
  obtain ⟨i, _, hi⟩ := exists_gluingBoundary_ne_zero_le H s t l r hst hs z (e := e) he
    (fun j _ ↦ hl j)
  exact hi (by rw [hz]; rfl)

namespace Gluing

local notation "ι" => vertex H s t l r

private theorem eq_zero_of_source_lt {i : V} (hl : ∀ e, s e < i → Function.Injective (l e))
    {z : ⨁ e, K e} {x : H i} (hz : (δ) z = lof R V H i x) {e : E} (he : s e < i) :
    z e = 0 := by
  by_contra h
  obtain ⟨a, ha, hza⟩ := exists_gluingBoundary_ne_zero_le H s t l r hst hs z h
    (fun j hj ↦ hl j (hj.trans_lt he))
  exact hza (by rw [hz, lof_eq_of, of_eq_of_ne _ _ _ (ha.trans_lt he).ne])

/-- If all source maps strictly to the left of a vertex are injective, the
kernel at that vertex is contained in the image of its outgoing edge. -/
theorem ker_vertex_le_range_left (e : E) (hl : ∀ j, s j < s e → Function.Injective (l j)) :
    (ι (s e)).ker ≤ (l e).range := by
  intro x hx
  obtain ⟨z, hz⟩ := (vertex_eq_zero_iff H s t l r (s e) x).mp hx
  refine ⟨z e, ?_⟩
  have ht (j : E) (hj : z j ≠ 0) (h : s e = t j) : False :=
    hj (eq_zero_of_source_lt H s t l r hst hs hl hz ((hst j).trans_eq h.symm))
  rw [← gluingBoundary_apply_source H s t l r hs z ht, hz, lof_eq_of, of_eq_same]

omit hs in
/-- Dually, injectivity strictly to the right bounds the kernel at the target
by the image of the incoming edge. -/
theorem ker_vertex_le_range_right (ht : Function.Injective t) (e : E)
    (hr : ∀ j, t e < t j → Function.Injective (r j)) :
    (ι (t e)).ker ≤ (r e).range := by
  have h : (vertex H t s r l (t e)).ker ≤ (r e).range := by
    let : LinearOrder V := inferInstanceAs (LinearOrder Vᵒᵈ)
    exact ker_vertex_le_range_left H t s r l (fun j ↦ hst j) ht e hr
  intro x hx
  apply h
  rw [mem_ker, vertex_eq_zero_iff, gluingBoundary_flip, range_neg]
  exact (vertex_eq_zero_iff H s t l r _ _).mp hx

/-- Only endpoint maps directed away from the specified vertex need to be injective. -/
theorem vertex_injective_of_outward (ht : Function.Injective t) (i : V)
    (hl : ∀ e, s e < i → Function.Injective (l e))
    (hr : ∀ e, i < t e → Function.Injective (r e)) : Function.Injective (ι i) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro x hx
  obtain ⟨z, hz⟩ := (vertex_eq_zero_iff H s t l r i x).mp hx
  have hz₀ : z = 0 := by
    apply _root_.DirectSum.ext
    intro e
    by_cases he : s e < i
    · exact eq_zero_of_source_lt H s t l r hst hs hl hz he
    have hz' : gluingBoundary H t s r l z = lof R V H i (-x) := by
      rw [gluingBoundary_flip, LinearMap.neg_apply, hz, map_neg]
    have he' := (not_lt.mp he).trans_lt (hst e)
    let : LinearOrder V := inferInstanceAs (LinearOrder Vᵒᵈ)
    exact eq_zero_of_source_lt H t s r l (fun j ↦ hst j) ht hr hz' he'
  rw [hz₀, map_zero] at hz
  exact of_injective i (show of H i x = of H i 0 by rw [map_zero]; exact hz.symm)

/-- With both endpoint families injective, each vertex embeds in the gluing. -/
theorem vertex_injective (hl : ∀ e, Function.Injective (l e)) (ht : Function.Injective t)
    (hr : ∀ e, Function.Injective (r e)) (i : V) : Function.Injective (ι i) :=
  vertex_injective_of_outward H s t l r hst hs ht i (fun e _ ↦ hl e) (fun e _ ↦ hr e)

end Gluing

end Ordered

end QPainleve.DirectSum
