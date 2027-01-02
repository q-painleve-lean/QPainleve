/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic

import TauCeti.RingTheory.PowerSeries.Basic

/-! # Localizing power series after a change of coefficients -/

public section

open scoped PowerSeries LaurentSeries

/-- The images of powers of the original coordinate also give the Laurent localization. -/
local instance QPainleve.LaurentSeries.isLocalization_map_powers_X
    {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S] :
    IsLocalization (Algebra.algebraMapSubmonoid S⟦X⟧
      (Submonoid.powers (PowerSeries.X : R⟦X⟧))) S⸨X⸩ := by
  rw [Algebra.algebraMapSubmonoid_powers, PowerSeries.algebraMap_X]
  exact LaurentSeries.of_powerSeries_localization
