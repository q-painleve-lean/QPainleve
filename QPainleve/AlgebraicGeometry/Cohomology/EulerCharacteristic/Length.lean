/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-! # Length Euler characteristic for modules of finite support -/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Euler characteristic of an object isomorphic to zero. -/
theorem lengthEulerChar_eq_zero_of_isZero (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M : X.Modules} (h : IsZero M) : lengthEulerChar R M = 0 := by
  rw [lengthEulerChar_eq_sum_range R M (n := 0) fun i _ ↦ subsingleton_cohomology_of_isZero h i,
    Finset.sum_range_zero]

/-- Finite support makes the full Euler characteristic agree with every positive truncation. -/
theorem lengthEulerChar_eq_eulerCharBelow_of_finite_stalkSupport (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [JacobsonSpace X] (M : X.Modules)
    (h : M.stalkSupport.Finite) (n : ℕ) :
    lengthEulerChar k M = eulerCharBelow k X M (n + 1) := by
  refine lengthEulerChar_eq_eulerCharBelow k M ?_
  rintro (_ | i) hi
  · omega
  · exact M.subsingleton_cohomology_succ_of_finite_support
      (h.subset fun _ hx ↦ mem_stalkSupport.mpr hx) i

end AlgebraicGeometry.Scheme.Modules
