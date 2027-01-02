/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic

/-! # The polynomial variable acts invertibly over Laurent series -/

public section

open scoped LaurentSeries PowerSeries
open Polynomial

namespace QPainleve

variable {R : Type*} [CommSemiring R]

/-- The polynomial variable maps to the distinguished Laurent series unit. -/
theorem laurentSeries_algebraMap_X_eq_unitX :
    algebraMap R[X] R⸨X⸩ X = ↑(TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) := by
  rw [IsScalarTower.algebraMap_apply R[X] R⟦X⟧ R⸨X⸩,
    show algebraMap R[X] R⟦X⟧ (X : R[X]) = PowerSeries.X from Polynomial.coe_X,
    _root_.LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X,
    TauCeti.LaurentSeries.val_unitX]

/-- The polynomial coordinate is invertible in the Laurent series ring. -/
theorem laurentSeries_isUnit_algebraMap_X : IsUnit (algebraMap R[X] R⸨X⸩ X) :=
  ⟨TauCeti.LaurentSeries.unitX, laurentSeries_algebraMap_X_eq_unitX.symm⟩

/-- Multiplication by the polynomial coordinate on any compatible Laurent
series module is bijective. -/
theorem laurentSeries_X_smul_bijective (W : Type*) [AddCommMonoid W] [Module R[X] W]
    [Module R⸨X⸩ W] [IsScalarTower R[X] R⸨X⸩ W] :
    Function.Bijective fun w : W ↦ (X : R[X]) • w := by
  simpa only [algebraMap_smul] using
    (laurentSeries_isUnit_algebraMap_X (R := R)).smul_bijective (β := W)

end QPainleve
