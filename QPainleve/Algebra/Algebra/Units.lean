/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
import TauCeti.Algebra.Group.Units.Basic

/-!
# Centrality and powers of scalar units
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

/-- A scalar inverted by an algebra acts invertibly on each module over it. -/
theorem IsUnit.algebraMap_moduleEnd {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {r : R} (h : IsUnit (algebraMap R S r)) (Q : Type*) [AddCommMonoid Q]
    [Module R Q] [Module S Q] [IsScalarTower R S Q] :
    IsUnit (algebraMap R (Module.End R Q) r) := by
  rw [← (Algebra.lsmul R (A := S) R Q).commutes]
  exact h.map _
