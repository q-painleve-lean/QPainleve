/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.JacobsonSpace

/-! # Closed subsets concentrated in a single codimension -/

public section

open Order

attribute [local instance] specializationOrder in
/-- A closed subset in codimension at least n consists of closed points if
its closed points have codimension at most n. -/
theorem IsClosed.subset_closedPoints_of_coheight {X : Type*} [TopologicalSpace X]
    [T0Space X] [CompactSpace X] {s : Set X} (hs : IsClosed s) {n : ℕ}
    (h : ∀ x ∈ s, n ≤ coheight x)
    (hc : ∀ x : X, IsClosed ({x} : Set X) → x ∈ s → coheight x ≤ n) :
    s ⊆ closedPoints X := by
  intro x hx
  obtain ⟨y, hxy, hy⟩ := isClosed_closure.exists_closed_singleton (Set.singleton_nonempty x).closure
  have hyx : y ≤ x := specializes_iff_mem_closure.mpr hxy
  have hle := hc y hy (closure_minimal (Set.singleton_subset_iff.mpr hx) hs hxy)
  rcases hyx.eq_or_lt with rfl | hlt
  · exact hy
  have hfin : coheight x < ⊤ := (coheight_anti hyx).trans_lt (hle.trans_lt (by simp))
  exact ((coheight_strictAnti hlt hfin).not_ge (hle.trans (h x hx))).elim
