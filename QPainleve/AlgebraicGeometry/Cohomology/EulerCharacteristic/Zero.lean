/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

/-! # Euler characteristic of the zero sheaf -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A zero sheaf contributes nothing to the Euler characteristic at any cutoff. -/
@[simp] theorem eulerCharBelow_eq_zero_of_isZero {M : X.Modules} (h : IsZero M) (b : ℕ) :
    eulerCharBelow k X M b = 0 := by
  rw [eulerCharBelow_eq_of_subsingleton_cohomology k M (Nat.zero_le b)
    (fun i _ _ ↦ subsingleton_cohomology_of_isZero h i), eulerCharBelow_zero]

end AlgebraicGeometry.Scheme.Modules
