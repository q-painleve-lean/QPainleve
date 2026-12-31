/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Compactness from an affine open cover -/

public section

namespace AlgebraicGeometry.Scheme

/-- A scheme covered by two affine opens is quasi-compact. -/
theorem compactSpace_of_two_affine_opens {X : Scheme} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hc : U ⊔ V = ⊤) : CompactSpace X := by
  constructor
  simpa only [← TopologicalSpace.Opens.coe_sup, hc, TopologicalSpace.Opens.coe_top] using
    hU.isCompact.union hV.isCompact

end AlgebraicGeometry.Scheme
