/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs

/-!
# Centrality of scalar units
-/

public section

/-- Scalar units commute with every unit of the algebra. -/
theorem Algebra.commute_units_map_left {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Rˣ) (f : Aˣ) : Commute (Units.map (algebraMap R A : R →* A) u) f :=
  Commute.units_of_val (Algebra.commute_algebraMap_left _ _)

/-- Forget the units in a twisted commutation relation. -/
theorem Algebra.mul_eq_smul_of_units_mul_eq {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {F X : Aˣ} {q : Rˣ}
    (h : F * X = Units.map (algebraMap R A : R →* A) q * X * F) :
    (F : A) * X = q • ((X : A) * F) := by
  rw [Units.smul_def, Algebra.smul_def, ← mul_assoc]
  exact congrArg Units.val h
