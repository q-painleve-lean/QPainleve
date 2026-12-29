/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.Maps.Basic
import QPainleve.Data.Set.KernImage

/-! # Openness of fibre containment along a closed composite -/

public section

/-- Fibre containment on a range is open if the composite is closed and the test
set pulls back to an open. No topology on the intermediate space is needed. -/
theorem IsClosedMap.isOpen_setOf_preimage_singleton_inter_subset {X S Z : Type*}
    [TopologicalSpace S] [TopologicalSpace Z] {f : X → S} {i : Z → X}
    (hc : IsClosedMap (f ∘ i)) {A : Set X} (h : Set.range i = A)
    {U : Set X} (ho : IsOpen (i ⁻¹' U)) :
    IsOpen {s | f ⁻¹' {s} ∩ A ⊆ U} := by
  rw [Set.setOf_preimage_singleton_inter_subset_eq_kernImage f i h]
  exact isClosedMap_iff_kernImage.mp hc ho
