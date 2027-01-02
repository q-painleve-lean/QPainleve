/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-! # Restricting scalars from Laurent series through power series -/

public section

open scoped LaurentSeries PowerSeries

/-- Restricting Laurent scalars through power series agrees with the coefficient action. -/
local instance QPainleve.LaurentSeries.isScalarTower_of_powerSeries {R M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] : IsScalarTower R R⸨X⸩ M :=
  .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

/-- Restricting extended Laurent scalars through extended power series agrees with the
base power series action. -/
local instance QPainleve.LaurentSeries.isScalarTower_of_powerSeries_map {R S N : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid N] [Module R⟦X⟧ N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower R⟦X⟧ S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N] : IsScalarTower R⟦X⟧ S⸨X⸩ N :=
  .to₁₃₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ N

open TauCeti.LaurentSeries in
/-- The Laurent coordinate unit acts by the power series variable. -/
theorem QPainleve.LaurentSeries.unitX_smul_eq_X_smul
    {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] (x : M) :
    (unitX : R⸨X⸩ˣ) • x = (PowerSeries.X : R⟦X⟧) • x := by
  rw [Units.smul_def, val_unitX, ← HahnSeries.ofPowerSeries_X,
    ← LaurentSeries.coe_algebraMap, IsScalarTower.algebraMap_smul]

open TauCeti.LaurentSeries in
/-- Power series linear maps commute with the action of the Laurent coordinate unit. -/
@[simp] theorem LinearMap.map_unitX_smul
    {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] [AddCommMonoid N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] (f : M →ₗ[R⟦X⟧] N) (x : M) :
    f ((unitX : R⸨X⸩ˣ) • x) = (unitX : R⸨X⸩ˣ) • f x := by
  rw [QPainleve.LaurentSeries.unitX_smul_eq_X_smul, QPainleve.LaurentSeries.unitX_smul_eq_X_smul,
    f.map_smul]

open TauCeti.LaurentSeries in
/-- Power series linearity alone intertwines the coordinate units
on punctured modules over different coefficient rings. -/
theorem LinearMap.map_unitX_smul_of_algebra
    {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [AddCommMonoid N]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [Module R⟦X⟧ N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower R⟦X⟧ S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    (f : M →ₗ[R⟦X⟧] N) (x : M) :
    f ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • f x := by
  rw [QPainleve.LaurentSeries.unitX_smul_eq_X_smul, QPainleve.LaurentSeries.unitX_smul_eq_X_smul,
    map_smul, ← algebraMap_smul S⟦X⟧ (PowerSeries.X : R⟦X⟧), PowerSeries.algebraMap_X]
