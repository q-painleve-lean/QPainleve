/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Localization.BaseChange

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

namespace IsBaseChange

variable {M N : Type*} [AddCommGroup M] [AddCommMonoid N]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [Module R⟦X⟧ N] [Module R⸨X⸩ N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower R⟦X⟧ S⟦X⟧ N]
    [IsScalarTower R⟦X⟧ R⸨X⸩ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N] [IsScalarTower R⸨X⸩ S⸨X⸩ N]

/-- On punctured modules, Laurent scalar extension is equivalent to
power series scalar extension of the restricted map. -/
theorem restrictScalars_powerSeries_iff (f : M →ₗ[R⸨X⸩] N) :
    IsBaseChange S⟦X⟧ (f.restrictScalars R⟦X⟧) ↔ IsBaseChange S⸨X⸩ f := by
  have : Algebra.IsPushout R⟦X⟧ R⸨X⸩ S⟦X⟧ S⸨X⸩ := Algebra.isPushout_laurentSeries.symm
  exact restrictScalars_iff_of_isPushout f

end IsBaseChange
