/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Tower
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Algebra.Hom

/-!
# Scalar units and their images along towers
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

section Tower

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [Semiring T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Images of a unit along a scalar tower agree with its direct image. -/
theorem Units.map_algebraMap_trans {q : Rˣ} {p : Sˣ} {r : Tˣ}
    (hp : Units.map (algebraMap R S : R →* S) q = p)
    (hr : Units.map (algebraMap S T : S →* T) p = r) :
    Units.map (algebraMap R T : R →* T) q = r := by
  subst p r
  exact ((IsScalarTower.toAlgHom R S T).units_map_units_map_algebraMap q).symm

/-- Transport a tuple of units through a scalar tower. -/
theorem Units.map_algebraMap_comp_trans {ι : Type*} {t : ι → Rˣ} {s : ι → Sˣ} {b : ι → Tˣ}
    (hs : Units.map (algebraMap R S : R →* S) ∘ t = s)
    (hb : Units.map (algebraMap S T : S →* T) ∘ s = b) :
    Units.map (algebraMap R T : R →* T) ∘ t = b :=
  funext fun i ↦ Units.map_algebraMap_trans (congrFun hs i) (congrFun hb i)

end Tower
