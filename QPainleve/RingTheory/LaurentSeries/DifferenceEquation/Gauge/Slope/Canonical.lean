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

local notation "λₘ" => fun i ↦ (a i : ℚ) / m i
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

/-- A pair is the chosen reduction exactly when it satisfies the defining conditions. -/
theorem slopeReduction_eq_iff (e : U) (he : e ∈ B(c + b)) {p : U × U} :
    slopeReduction a u q hc hb e he = p ↔ IsSlopeReduction a u q c e p :=
  (existsUnique_isSlopeReduction a u q hc hb he).choose_eq_iff

/-- Neither the bound on the slope gaps nor the admissible positive
precision affects the chosen pair. -/
theorem slopeReduction_eq_slopeReduction {b' c' : ℚ} (hc' : 0 < c')
    (hb' : ∀ i j, (a j : ℚ) / m j - (a i : ℚ) / m i ≤ b')
    (e : U) (he : e ∈ B(c + b)) (he' : e ∈ B(c' + b')) :
    slopeReduction a u q hc hb e he = slopeReduction a u q hc' hb' e he' :=
  (isSlopeReduction_slopeReduction a u q hc hb e he).eq
    (isSlopeReduction_slopeReduction a u q hc' hb' e he') hc hc' hb hc he

/-- An error confined to equal slopes is retained exactly, even in
the presence of repeated blocks. -/
@[simp] theorem slopeReduction_eq_of_noncompactPart_eq_zero (e : U) (he : e ∈ B(c + b))
    (h : noncompactPart (λₘ ∘ Sigma.fst) e = 0) : slopeReduction a u q hc hb e he = (0, e) := by
  have he' : e ∈ B(c) :=
    blockCutoffs_antitone (fun i _ ↦ le_add_of_nonneg_right (by simpa using hb i i)) he
  apply (slopeReduction_eq_iff a u q hc hb e he).mpr
  refine ⟨Submodule.zero_mem _, he', noncompactPart_zero _, h, by simp, ?_, ?_⟩
  · rw [blockCutoffs_const_eq_weightedMatrixLattice] at he'
    exact isUnit_one_add_of_mem_weightedMatrixLattice_sub hc he'
  · simp [gaugeDifference_apply, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Specializing a normalized reduction gives the normalized reduction
of the specialized system. -/
@[simp] theorem map_slopeReduction (e : U) (he : e ∈ B(c + b))
    {S : Type*} [CommRing S] (f : R →+* S) :
    Prod.map (Matrix.map · (HahnSeries.mapRingHom f)) (Matrix.map · (HahnSeries.mapRingHom f))
        (slopeReduction a u q hc hb e he) =
      slopeReduction a (fun i j ↦ Units.map f.toMonoidHom (u i j))
        (Units.map f.toMonoidHom q) hc hb _ (mapRingHom_mem_blockCutoffs f he) := by
  symm
  apply (slopeReduction_eq_iff a _ _ hc hb _ (mapRingHom_mem_blockCutoffs f he)).mpr
  exact (isSlopeReduction_slopeReduction a u q hc hb e he).map f

end TauCeti.LaurentSeries
