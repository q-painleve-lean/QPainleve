/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Group.Commute.Units

/-!
# Centrality of scalar units
-/

public section

/-- Scalar units commute with every unit of the algebra. -/
theorem Algebra.commute_units_map_left {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Rˣ) (f : Aˣ) : Commute (Units.map (algebraMap R A : R →* A) u) f :=
  Commute.units_of_val (Algebra.commute_algebraMap_left _ _)
