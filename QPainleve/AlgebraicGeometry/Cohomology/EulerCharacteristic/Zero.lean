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
theorem eulerCharBelow_eq_zero_of_isZero {M : X.Modules} (h : IsZero M) (b : ℕ) :
    eulerCharBelow k X M b = 0 := by
  induction b with
  | zero => exact eulerCharBelow_zero k M
  | succ b ih =>
    have := subsingleton_cohomology_of_isZero h b
    rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton, Nat.cast_zero,
      mul_zero, add_zero]

end AlgebraicGeometry.Scheme.Modules
