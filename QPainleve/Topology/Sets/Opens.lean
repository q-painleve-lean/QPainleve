/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.Sets.Opens

/-! # Finite intersections of open sets -/

public section

namespace TopologicalSpace.Opens

/-- A set lies in a finite intersection of opens exactly when each open contains it. -/
theorem subset_iInf_iff {I X : Type*} [TopologicalSpace X] [Finite I]
    {s : Set X} {U : I → Opens X} :
    s ⊆ (⨅ i, U i : Opens X) ↔ ∀ i, s ⊆ U i := by
  rw [coe_iInf, Set.subset_iInter_iff]

end TopologicalSpace.Opens
