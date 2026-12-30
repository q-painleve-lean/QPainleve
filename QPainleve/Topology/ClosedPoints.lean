/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.Separation.Basic

/-! # Closed specializations in a compact closed subset -/

public section

/-- Each point of a compact closed subset specializes to a point closed in the ambient space. -/
theorem IsCompact.exists_specializes_isClosed {X : Type*} [TopologicalSpace X] [T0Space X]
    {s : Set X} (hsc : IsCompact s) (hs : IsClosed s) {x : X} (hx : x ∈ s) :
    ∃ y ∈ s, x ⤳ y ∧ IsClosed ({y} : Set X) := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hsc
  obtain ⟨y, hy, hc⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty (⟨x, hx⟩ : s)).closure
  exact ⟨y, y.property, (specializes_iff_mem_closure.mpr hy).map continuous_subtypeVal,
    by simpa only [Set.image_singleton] using hs.isClosedMap_subtypeVal _ hc⟩
