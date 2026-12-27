/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
import TauCeti.Algebra.Group.Units.Basic

/-! # Integer powers of scalar units in an algebra -/

public section

/-- Left multiplication by a signed power of the image of a scalar unit
is the action of that power of the original unit. -/
theorem Units.coe_map_algebraMap_zpow_mul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (q : Rˣ) (i : ℤ) (x : A) :
    ↑((Units.map (algebraMap R A : R →* A) q) ^ i) * x = q ^ i • x := by
  rw [← Units.map_val_zpow (g := algebraMap R A) (u := q) rfl, Units.smul_def, Algebra.smul_def]
