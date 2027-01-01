/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.PowerSeries.Basic

/-! # Base change from power series to Laurent series -/

public section

open scoped PowerSeries LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]

/-- Changing the power series ring and inverting the parameter commute. -/
theorem Algebra.isPushout_laurentSeries :
    Algebra.IsPushout R⟦X⟧ S⟦X⟧ R⸨X⸩ S⸨X⸩ := by
  let T := Submonoid.powers (PowerSeries.X : R⟦X⟧)
  have : IsLocalization (Algebra.algebraMapSubmonoid S⟦X⟧ T) S⸨X⸩ := by
    unfold T
    rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_X]
    exact LaurentSeries.of_powerSeries_localization
  exact Algebra.isPushout_of_isLocalization T _ _ _

variable {M N : Type*} [AddCommGroup M] [AddCommMonoid N]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N] [IsScalarTower R⸨X⸩ S⸨X⸩ N]

/-- On punctured modules, Laurent scalar extension is equivalent to
power series scalar extension of the restricted map. -/
theorem LinearMap.isBaseChange_restrictScalars_powerSeries_iff (f : M →ₗ[R⸨X⸩] N) :
    IsBaseChange S⟦X⟧ (f.restrictScalars R⟦X⟧) ↔ IsBaseChange S⸨X⸩ f := by
  have : Algebra.IsPushout R⟦X⟧ R⸨X⸩ S⟦X⟧ S⸨X⸩ := Algebra.isPushout_laurentSeries.symm
  exact LinearMap.isBaseChange_restrictScalars_iff_of_isPushout f

namespace QPainleve.LaurentSeries

open TauCeti.LaurentSeries Submodule
open scoped Pointwise

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra R⸨X⸩ S⸨X⸩]

/-- Compatibility on power series characterizes the Laurent algebra
structure. This also supplies the tower for the coefficientwise map. -/
theorem isScalarTower_iff_algebraMap_eq_mapRingHom :
    IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩ ↔
      algebraMap R⸨X⸩ S⸨X⸩ = HahnSeries.mapRingHom (algebraMap R S) := by
  constructor
  · intro h
    let f := algebraMap R⸨X⸩ S⸨X⸩
    let g : R⸨X⸩ →+* S⸨X⸩ := HahnSeries.mapRingHom (algebraMap R S)
    have hp : f.comp (algebraMap R⟦X⟧ R⸨X⸩) = g.comp (algebraMap R⟦X⟧ R⸨X⸩) := by
      unfold f g
      rw [← IsScalarTower.algebraMap_eq, mapRingHom_comp_algebraMap,
        IsScalarTower.algebraMap_eq R⟦X⟧ S⟦X⟧ S⸨X⸩]
      rfl
    have hu : Units.map f.toMonoidHom unitX = Units.map g.toMonoidHom unitX := by
      apply Units.ext
      simpa only [RingHom.comp_apply, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X,
        Units.coe_map, RingHom.coe_toMonoidHom, val_unitX] using DFunLike.congr_fun hp PowerSeries.X
    apply RingHom.ext
    intro x
    change f x = g x
    rw [← x.single_order_mul_powerSeriesPart, map_mul, map_mul, ← val_unitX_zpow]
    congr 1
    · exact congrArg Units.val (show Units.map f.toMonoidHom (unitX ^ x.order) =
        Units.map g.toMonoidHom (unitX ^ x.order) by rw [map_zpow, map_zpow, hu])
    · exact DFunLike.congr_fun hp x.powerSeriesPart
  · intro h
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [h, ← RingHom.comp_apply, mapRingHom_comp_algebraMap,
      IsScalarTower.algebraMap_apply R⟦X⟧ S⟦X⟧ S⸨X⸩]
    rfl

variable [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]

/-- The coefficient map preserves the coordinate unit. -/
@[simp] theorem units_map_algebraMap_unitX :
    Units.map (algebraMap R⸨X⸩ S⸨X⸩ : R⸨X⸩ →* S⸨X⸩) unitX = unitX := by
  rw [isScalarTower_iff_algebraMap_eq_mapRingHom.mp inferInstance]
  exact map_mapRingHom_unitX (algebraMap R S)

variable {M N : Type*}
    [AddCommMonoid M] [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommMonoid N] [Module S⟦X⟧ N] [Module S⸨X⸩ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    [Module R⸨X⸩ N] [IsScalarTower R⸨X⸩ S⸨X⸩ N]

/-- Extending the coefficients of a power series submodule commutes with
any integral shift by the Laurent coordinate. -/
theorem span_image_unitX_zpow (f : M →ₗ[R⸨X⸩] N) (a : ℤ)
    (P : Submodule R⟦X⟧ M) :
    span S⟦X⟧ (f '' (↑((unitX : R⸨X⸩ˣ) ^ a • P) : Set M)) =
      (unitX : S⸨X⸩ˣ) ^ a • span S⟦X⟧ (f '' (P : Set M)) := by
  have he (x : M) : f ((unitX : R⸨X⸩ˣ) ^ a • x) = (unitX : S⸨X⸩ˣ) ^ a • f x := by
    rw [Units.smul_def, map_smul, ← algebraMap_smul S⸨X⸩,
      ← units_map_algebraMap_unitX (R := R) (S := S), ← map_zpow]
    rfl
  change span S⟦X⟧ (f '' ((unitX : R⸨X⸩ˣ) ^ a • (P : Set M))) = _
  rw [← Set.image_smul, Set.image_comm he, Set.image_smul, span_smul]
  rfl

end QPainleve.LaurentSeries
