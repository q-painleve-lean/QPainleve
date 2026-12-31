/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.RegularChart
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-!
# The Picard group of a regular affine toric chart

Over a factorial domain, every line bundle on a regular affine toric chart is trivial.
-/

public section

open AlgebraicGeometry

namespace TauCeti.Toric

open TauCeti.AlgebraicGeometry (LineBundleClass)

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- A regular affine toric chart over a factorial domain has trivial Picard group. -/
theorem IsRegularCone.subsingleton_lineBundleClass_affineChart
    (hσ : IsRegularCone i σ) (hi : IsIntegralLattice i)
    (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    Subsingleton (LineBundleClass (Spec (.of (affineChartRing R hi σ)))) := by
  have := hσ.uniqueFactorizationMonoid_affineChartRing R hi
  have : IsDomain (affineChartRing R hi σ) := NoZeroDivisors.to_isDomain _
  exact LineBundleClass.subsingleton_spec (affineChartRing R hi σ)

end TauCeti.Toric
