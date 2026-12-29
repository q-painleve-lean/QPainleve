/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length

/-! # Length Euler characteristic of a zero module -/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Euler characteristic of an object isomorphic to zero. -/
@[simp] theorem lengthEulerChar_eq_zero_of_isZero (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M : X.Modules} (h : IsZero M) : lengthEulerChar R M = 0 := by
  rw [lengthEulerChar_eq_sum_range R M (n := 0) fun i _ ↦ subsingleton_cohomology_of_isZero h i,
    Finset.sum_range_zero]

end AlgebraicGeometry.Scheme.Modules
