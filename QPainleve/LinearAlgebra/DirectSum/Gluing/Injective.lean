/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Basic
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.DirectSum.LinearMap

/-!
# Injectivity in an ordered gluing

A minimal source in a finite relation detects a nonzero boundary component.
This argument needs uniqueness of sources only up to the edge under study.
Reversing the edges gives the corresponding result at a maximal target.
A vertex therefore embeds if the endpoint maps pointing away from it are
injective, with uniqueness required only on the two corresponding sides.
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

/-- An edge contributes zero to the boundary at every vertex other than its endpoints. -/
theorem component_gluingBoundary_lof_eq_zero {i : V} {e : E}
    (hs : i ≠ s e) (ht : i ≠ t e) (x : K e) :
    ((component R V H i).comp (δ)) (lof R E K e x) = 0 := by
  rw [comp_apply, gluingBoundary_lof, map_sub]
  change (of H (s e) _ : ⨁ j, H j) i - (of H (t e) _ : ⨁ j, H j) i = _
  rw [of_eq_of_ne _ _ _ hs, of_eq_of_ne _ _ _ ht, sub_self]

/-- If the support has no incoming edge and no other edge with this source,
the boundary at the source equals the outgoing contribution. -/
theorem gluingBoundary_apply_source (z : ⨁ e, K e) {e : E}
    (hs : ∀ j, z j ≠ 0 → j ≠ e → s e ≠ s j)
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
    have hz := DFinsupp.mem_support_iff.mp hj
    exact component_gluingBoundary_lof_eq_zero H s t l r (hs j hz hje) (ht j hz) (z j)
  · intro he
    simp [show z e = 0 by simpa using he]

section Ordered

variable [Preorder V]

/-- Injectivity up to the source of a supported edge forces a nonzero boundary
component weakly to its left. -/
theorem exists_gluingBoundary_ne_zero_le (z : ⨁ e, K e) {e : E} (he : z e ≠ 0)
    (hst : ∀ j, t j ≤ s e → s j < t j) (hs : Set.InjOn s {j | s j ≤ s e})
    (hl : ∀ j, s j ≤ s e → Function.Injective (l j)) :
    ∃ i ≤ s e, (δ) z i ≠ 0 := by
  classical
  have he' : e ∈ DFinsupp.support z := DFinsupp.mem_support_iff.mpr he
  obtain ⟨a, hje, hamem, hjmin⟩ := (DFinsupp.support z |>.image s).exists_le_minimal
    (Finset.mem_image_of_mem s he')
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hamem
  have hz := DFinsupp.mem_support_iff.mp hj
  refine ⟨s j, hje, ?_⟩
  rw [gluingBoundary_apply_source H s t l r z (e := j)
    (fun k _ hkj h ↦ hkj (hs (h.ge.trans hje) hje h.symm))
    (fun k hk h ↦ ?_)]
  · exact (map_ne_zero_iff _ (hl j hje)).mpr hz
  · have hkt := h.symm.le.trans hje
    have hkj := (hst k hkt).trans_eq h.symm
    exact hkj.not_ge (hjmin (Finset.mem_image_of_mem s (DFinsupp.mem_support_iff.mpr hk)) hkj.le)

/-- Injectivity of just the source maps suffices for the boundary. -/
theorem gluingBoundary_injective (hst : ∀ e, s e < t e) (hs : Function.Injective s)
    (hl : ∀ e, Function.Injective (l e)) : Function.Injective (δ) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro z hz
  apply _root_.DirectSum.ext
  intro e
  by_contra he
  obtain ⟨i, _, hi⟩ := exists_gluingBoundary_ne_zero_le H s t l r z (e := e) he
    (fun j _ ↦ hst j) hs.injOn (fun j _ ↦ hl j)
  exact hi (by rw [hz]; rfl)

/-- Vanishing of the boundary strictly below a cut forces vanishing of every
edge coefficient with source below the cut, under the local source hypotheses. -/
theorem apply_eq_zero_of_gluingBoundary_eq_zero_of_source_lt {i : V}
    (hst : ∀ j, t j < i → s j < t j) (hs : Set.InjOn s {j | s j < i})
    (hl : ∀ j, s j < i → Function.Injective (l j))
    {z : ⨁ e, K e} (hz : ∀ a < i, (δ) z a = 0) {e : E} (he : s e < i) :
    z e = 0 := by
  by_contra h
  obtain ⟨a, ha, hza⟩ := exists_gluingBoundary_ne_zero_le H s t l r z h
    (fun j hj ↦ hst j (hj.trans_lt he))
    (hs.mono fun _ hj ↦ lt_of_le_of_lt hj he) (fun j hj ↦ hl j (hj.trans_lt he))
  exact hza (hz a (ha.trans_lt he))

namespace Gluing

local notation "ι" => vertex H s t l r

/-- If sources are unique up to this vertex and the source maps strictly
to its left are injective, its kernel lies in the outgoing edge image. -/
theorem ker_vertex_le_range_left (e : E)
    (hst : ∀ j, t j ≤ s e → s j < t j) (hs : Set.InjOn s {j | s j ≤ s e})
    (hl : ∀ j, s j < s e → Function.Injective (l j)) :
    (ι (s e)).ker ≤ (l e).range := by
  intro x hx
  obtain ⟨z, hz⟩ := (vertex_eq_zero_iff H s t l r (s e) x).mp hx
  refine ⟨z e, ?_⟩
  have ht (j : E) (hj : z j ≠ 0) (h : s e = t j) : False := by
    apply hj
    exact apply_eq_zero_of_gluingBoundary_eq_zero_of_source_lt H s t l r
      (fun k hk ↦ hst k hk.le) (hs.mono fun _ hk ↦ le_of_lt hk) hl
      (fun a ha ↦ by rw [hz, lof_eq_of, of_eq_of_ne _ _ _ ha.ne])
      ((hst j h.symm.le).trans_eq h.symm)
  rw [← gluingBoundary_apply_source H s t l r z (e := e)
    (fun j _ hje h ↦ hje (hs h.ge le_rfl h.symm)) ht,
    hz, lof_eq_of, of_eq_same]

/-- Dually, uniqueness of targets from this vertex onwards and injectivity
strictly to its right bound its kernel by the incoming edge image. -/
theorem ker_vertex_le_range_right (e : E)
    (hst : ∀ j, t e ≤ s j → s j < t j) (ht : Set.InjOn t {j | t e ≤ t j})
    (hr : ∀ j, t e < t j → Function.Injective (r j)) :
    (ι (t e)).ker ≤ (r e).range := by
  have h : (vertex H t s r l (t e)).ker ≤ (r e).range := by
    let : Preorder V := inferInstanceAs (Preorder Vᵒᵈ)
    exact ker_vertex_le_range_left H t s r l e hst ht hr
  intro x hx
  apply h
  rw [mem_ker, vertex_eq_zero_iff, gluingBoundary_flip, range_neg]
  exact (vertex_eq_zero_iff H s t l r _ _).mp hx

/-- A vertex embeds if sources are unique below it, targets are unique above it,
and the maps pointing away from it are injective. -/
theorem vertex_injective_of_outward (hst : ∀ e, s e < t e) (i : V)
    (hs : Set.InjOn s {e | s e < i}) (ht : Set.InjOn t {e | i < t e})
    (hl : ∀ e, s e < i → Function.Injective (l e))
    (hr : ∀ e, i < t e → Function.Injective (r e)) : Function.Injective (ι i) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro x hx
  obtain ⟨z, hz⟩ := (vertex_eq_zero_iff H s t l r i x).mp hx
  classical
  have hi : (δ) z i = 0 := by
    change ((component R V H i).comp (δ)) z = _
    rw [directSum_apply_eq_sum_support]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hne := DFinsupp.mem_support_iff.mp he
    refine component_gluingBoundary_lof_eq_zero H s t l r (i := i) (e := e) ?_ ?_ (z e)
    · intro h
      have hz' (a : V) (ha : i < a) : gluingBoundary H t s r l z a = 0 := by
        rw [gluingBoundary_flip, LinearMap.neg_apply, hz, DFinsupp.neg_apply, lof_eq_of,
          of_eq_of_ne _ _ _ ha.ne', neg_zero]
      have he' : i < t e := h.trans_lt (hst e)
      let : Preorder V := inferInstanceAs (Preorder Vᵒᵈ)
      exact hne (apply_eq_zero_of_gluingBoundary_eq_zero_of_source_lt H t s r l
        (fun j _ ↦ hst j) ht hr hz' he')
    · intro h
      exact hne (apply_eq_zero_of_gluingBoundary_eq_zero_of_source_lt H s t l r
        (fun j _ ↦ hst j) hs hl
        (fun a ha ↦ by rw [hz, lof_eq_of, of_eq_of_ne _ _ _ ha.ne])
        ((hst e).trans_eq h.symm))
  rwa [hz, lof_eq_of, of_eq_same] at hi

/-- With both endpoint families injective, each vertex embeds in the gluing. -/
theorem vertex_injective (hst : ∀ e, s e < t e) (hs : Function.Injective s)
    (hl : ∀ e, Function.Injective (l e)) (ht : Function.Injective t)
    (hr : ∀ e, Function.Injective (r e)) (i : V) : Function.Injective (ι i) :=
  vertex_injective_of_outward H s t l r hst i hs.injOn ht.injOn (fun e _ ↦ hl e) (fun e _ ↦ hr e)

/-- For an ordered gluing with distinct sources and distinct targets,
all vertices embed precisely when the two legs of each edge have the
same kernel. Quotienting out these kernels permits redundant edge data. -/
theorem forall_vertex_injective_iff_ker_eq (hst : ∀ e, s e < t e)
    (hs : Function.Injective s) (ht : Function.Injective t) :
    (∀ i, Function.Injective (ι i)) ↔ ∀ e, ker (l e) = ker (r e) := by
  constructor
  · intro hi e
    ext x
    rw [mem_ker, mem_ker, ← (hi (s e)).eq_iff, ← (hi (t e)).eq_iff,
      map_zero, map_zero, vertex_left_eq_vertex_right]
  intro h
  let L (e) := (ker (l e)).liftQ (l e) le_rfl
  let D (e) := (ker (l e)).liftQ (r e) (h e).le
  have hL (e) : Function.Injective (L e) :=
    ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hD (e) : Function.Injective (D e) :=
    ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (h e).ge)
  let f := vertex H s t L D
  have hf (e) (x) : f (s e) (l e x) = f (t e) (r e x) :=
    vertex_left_eq_vertex_right H s t L D e (Submodule.Quotient.mk x)
  intro i x y hxy
  apply vertex_injective H s t L D hst hs hL ht hD i
  have he := congrArg (lift H s t l r f hf) hxy
  rw [lift_vertex, lift_vertex] at he
  exact he

end Gluing

end Ordered

end QPainleve.DirectSum
