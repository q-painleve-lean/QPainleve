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

/-- Restricting extended Laurent scalars through extended power series agrees with the
base power series action. -/
local instance QPainleve.LaurentSeries.isScalarTower_of_powerSeries_map {R S N : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid N] [Module R⟦X⟧ N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower R⟦X⟧ S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N] : IsScalarTower R⟦X⟧ S⸨X⸩ N :=
  .to₁₃₄ R⟦X⟧ S⟦X⟧ S⸨X⸩ N
