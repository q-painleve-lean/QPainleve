/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Tower
import TauCeti.Algebra.Group.Units.Basic

/-!
# Scalar units in algebras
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

/-- Left multiplication by a signed power of the image of a scalar unit
is the action of that power of the original unit. -/
theorem Units.coe_map_algebraMap_zpow_mul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (q : Rˣ) (i : ℤ) (x : A) :
    ↑((Units.map (algebraMap R A : R →* A) q) ^ i) * x = q ^ i • x := by
  rw [← Units.map_val_zpow (g := algebraMap R A) (u := q) rfl, Units.smul_def, Algebra.smul_def]

/-- In a tower of algebras, extending a unit twice agrees with direct extension. -/
@[simp] theorem Units.map_algebraMap_map_algebraMap {R S T : Type*}
    [CommSemiring R] [CommSemiring S] [Semiring T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (u : Rˣ) :
    (u.map (algebraMap R S : R →* S)).map (algebraMap S T : S →* T) =
      u.map (algebraMap R T : R →* T) :=
  Units.ext (IsScalarTower.algebraMap_apply R S T (u : R)).symm
