/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Slope.Reduction
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Coefficients

/-! # Base change of normalized slope reductions -/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} {m : ι → ℕ}

local notation "I" => (Σ i, ZMod (m i))

variable {R S : Type*} [CommRing R] [CommRing S]

local notation "φ(" f ")" => (HahnSeries.mapRingHom f : R⸨X⸩ →+* S⸨X⸩)
local notation "ψ(" f ")" => Units.map (RingHom.toMonoidHom f)
local notation "U" => Matrix I I R⸨X⸩

variable [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    {a : ι → ℤ} {u : ∀ i, ZMod (m i) → Rˣ} {q : Rˣ} {c : ℚ}

/-- The normalized pair specializes along any map of coefficient rings,
including reduction modulo a nilpotent ideal. -/
theorem IsSlopeReduction.map {e : U} {p : U × U}
    (h : IsSlopeReduction a u q c e p) (f : R →+* S) :
    IsSlopeReduction a (fun i j ↦ ψ(f) (u i j)) (ψ(f) q) c
      (e.map φ(f)) (p.1.map φ(f), p.2.map φ(f)) := by
  have hu {X : U} (hx : IsUnit (1 + X)) : IsUnit (1 + X.map φ(f)) := by
    simpa only [map_add, map_one, RingHom.mapMatrix_apply] using hx.map (φ(f)).mapMatrix
  refine ⟨mapRingHom_mem_blockCutoffs f h.gauge_mem, mapRingHom_mem_blockCutoffs f h.residual_mem,
    ?_, ?_, hu h.gauge_unit, hu h.residual_unit, ?_⟩
  · exact (map_offSlope _ _ _ (map_zero _)).symm.trans (congrArg (·.map φ(f)) h.gauge_off)
  · rw [← map_offSlope _ _ _ (map_zero _), h.residual_diag, Matrix.map_zero _ (map_zero _)]
  · have he := congrArg (·.map φ(f)) h.equation
    simpa only [mapRingHom_gaugeDifference, Matrix.map_zero _ (map_zero _), Matrix.map_mul,
      Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      blockDiagonal'_map _ _ (map_zero _), mapRingHom_cyclicMonomialMatrix] using he

end TauCeti.LaurentSeries
