/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Slope.BaseChange
import QPainleve.RingTheory.LaurentSeries.WeightedLattice.Multiplication

/-!
# Canonical reduction by slope

The normalization forces the gauge to have identity blocks within
each slope. The residual multiplier has only equal-slope blocks.
The construction is functorial in the coefficient ring.
-/

public noncomputable section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} {m : ι → ℕ}

local notation "I" => (Σ i, ZMod (m i))

variable {R : Type*} [CommRing R] [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (u : ∀ i, ZMod (m i) → Rˣ) (q : Rˣ)

local notation "U" => Matrix I I R⸨X⸩
local notation "B(" c ")" => blockCutoffs R R m (fun _ _ ↦ c)

variable {b c : ℚ} (hc : 0 < c) (hb : ∀ i j, (a j : ℚ) / m j - (a i : ℚ) / m i ≤ b)

/-- The normalized pair of corrections at the specified precision. -/
def slopeReduction (e : U) (he : e ∈ B(c + b)) : U × U :=
  (existsUnique_isSlopeReduction a u q hc hb he).choose

/-- The selected pair satisfies the normalization and the exact gauge equation. -/
theorem isSlopeReduction_slopeReduction (e : U) (he : e ∈ B(c + b)) :
    IsSlopeReduction a u q c e (slopeReduction a u q hc hb e he) :=
  (existsUnique_isSlopeReduction a u q hc hb he).choose_spec.1

/-- Characterization independent of the choice of solution. -/
theorem eq_slopeReduction_iff (e : U) (he : e ∈ B(c + b)) (p : U × U) :
    p = slopeReduction a u q hc hb e he ↔ IsSlopeReduction a u q c e p := by
  refine ⟨fun h ↦ h.symm ▸ isSlopeReduction_slopeReduction a u q hc hb e he, fun h ↦ ?_⟩
  exact (existsUnique_isSlopeReduction a u q hc hb he).unique h
    (isSlopeReduction_slopeReduction a u q hc hb e he)

/-- An error confined to equal slopes is retained exactly, even in
the presence of repeated blocks. -/
theorem slopeReduction_eq_of_offSlope_eq_zero (e : U) (he : e ∈ B(c + b))
    (h : offSlope m a e = 0) : slopeReduction a u q hc hb e he = (0, e) := by
  have he' : e ∈ B(c) :=
    blockCutoffs_antitone (fun i _ ↦ le_add_of_nonneg_right (by simpa using hb i i)) he
  rw [eq_comm, eq_slopeReduction_iff]
  refine ⟨Submodule.zero_mem _, he', map_zero _, h, by simp, ?_, ?_⟩
  · rw [blockCutoffs_const_eq_weightedMatrixLattice] at he'
    exact isUnit_one_add_of_mem_weightedMatrixLattice_sub hc he'
  · simp [gaugeDifference_apply, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Specializing a normalized reduction gives the normalized reduction
of the specialized system. -/
theorem map_slopeReduction (e : U) (he : e ∈ B(c + b))
    {S : Type*} [CommRing S] (f : R →+* S) :
    Prod.map (Matrix.map · (HahnSeries.mapRingHom f)) (Matrix.map · (HahnSeries.mapRingHom f))
        (slopeReduction a u q hc hb e he) =
      slopeReduction a (fun i j ↦ Units.map f.toMonoidHom (u i j))
        (Units.map f.toMonoidHom q) hc hb _ (mapRingHom_mem_blockCutoffs f he) := by
  rw [eq_slopeReduction_iff]
  exact (isSlopeReduction_slopeReduction a u q hc hb e he).map f

end TauCeti.LaurentSeries
