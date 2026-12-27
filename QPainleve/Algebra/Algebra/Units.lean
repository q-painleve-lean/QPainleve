/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs

/-!
# Scalar units in an algebra

Scalar units commute with every unit, also when the algebra is noncommutative.
-/

public theorem Algebra.commute_map_unit_left {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (a : Rˣ) (b : Aˣ) :
    Commute (Units.map (algebraMap R A) a) b :=
  Commute.units_of_val (Algebra.commute_algebraMap_left (a : R) (b : A))
