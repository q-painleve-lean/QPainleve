/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.Dilation.Gauge
public import TauCeti.RingTheory.LaurentSeries.Rescale

/-! # Scalar gauge transport for Laurent difference operators -/

public section

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {q : Rˣ} {a : R⟦X⟧}
  (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1)) (ha : constantCoeff a = 1)

/-- If g times the new matrix is the old matrix and gr is a principal
unit, the normalized gauge reduces the new matrix to r times the old one.
This identity also applies to rectangular matrices. -/
theorem rescale_dilationGauge_smul {M : Type*} [MulAction R⸨X⸩ M]
    {g r : R⸨X⸩} (h : g * r = a) {D D' : M} (hD : g • D' = D) :
    rescale q (dilationGauge (q := (q : R)) hq ha).val • D' =
      ((dilationGauge hq ha).val : R⸨X⸩) • r • D := by
  rw [rescale_coe, PowerSeries.rescale_dilationGauge, PowerSeries.coe_mul, ← h, ← hD,
    ← mul_smul, ← mul_smul, mul_comm, mul_comm g r, mul_assoc]

end TauCeti.LaurentSeries
