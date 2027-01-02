/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic

/-! # Restricting scalars from Laurent series through power series -/

public section

open scoped LaurentSeries PowerSeries

/-- Restricting Laurent scalars through power series agrees with the coefficient action. -/
local instance QPainleve.LaurentSeries.isScalarTower_of_powerSeries {R M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] : IsScalarTower R R⸨X⸩ M :=
  .to₁₃₄ R R⟦X⟧ R⸨X⸩ M

open TauCeti.LaurentSeries in
/-- Power series linear maps commute with the action of the Laurent coordinate unit. -/
@[simp] theorem LinearMap.map_unitX_smul
    {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] [AddCommMonoid N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] (f : M →ₗ[R⟦X⟧] N) (x : M) :
    f ((unitX : R⸨X⸩ˣ) • x) = (unitX : R⸨X⸩ˣ) • f x := by
  have he : (↑(unitX : R⸨X⸩ˣ) : R⸨X⸩) = algebraMap R⟦X⟧ R⸨X⸩ PowerSeries.X := by
    rw [val_unitX, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
  rw [Units.smul_def, Units.smul_def, he, IsScalarTower.algebraMap_smul,
    IsScalarTower.algebraMap_smul, f.map_smul]
