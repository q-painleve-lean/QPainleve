/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Ideal

/-! # Noetherian Laurent series over a Noetherian ring -/

public section

open scoped LaurentSeries PowerSeries

/-- Laurent series are Noetherian by localization at the powers of the variable. -/
instance LaurentSeries.instIsNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing R⸨X⸩ :=
  IsLocalization.isNoetherianRing (Submonoid.powers (PowerSeries.X : R⟦X⟧)) _ inferInstance
