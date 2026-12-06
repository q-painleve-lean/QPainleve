/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Boundary.Node.Basic

/-! # Effective Cartier boundaries of regular toric surfaces -/

public section

open AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- The toric boundary of a complete regular surface is effective Cartier. -/
theorem isEffectiveCartier_boundaryIdeal [Nonempty Φ.cones] (hΦ : Φ.IsRegular)
    (_hc : Φ.IsComplete) (_hrank : Module.finrank ℤ N = 2) :
    (Φ.toricBoundaryIdeal k inferInstance).IsEffectiveCartier :=
  Φ.isEffectiveCartier_toricBoundaryIdeal k hΦ

end TauCeti.Toric.Fan
