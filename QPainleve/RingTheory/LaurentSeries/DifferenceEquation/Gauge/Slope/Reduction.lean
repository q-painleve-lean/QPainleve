/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Slope.Correction
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Basic
import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Frame

/-! # The gauge equation for the reduced system -/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} {m : ι → ℕ}

local notation "I" => (Σ i, ZMod (m i))

variable {R : Type*} [CommRing R] [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (u : ∀ i, ZMod (m i) → Rˣ) (q : Rˣ)

local notation "D" => blockDiagonal' (fun i ↦ cyclicMonomialMatrix (a i) (u i))
local notation "U" => Matrix I I R⸨X⸩
local notation "B(" c ")" => blockCutoffs R R m (fun _ _ ↦ c)
local notation "λₘ" => fun i ↦ (a i : ℚ) / m i

/-- The diagonal model is invertible over the Laurent series ring. -/
theorem isUnit_blockDiagonal'_cyclicMonomialMatrix : IsUnit D := by
  rw [← blockDiagonal'RingHom_apply]
  exact IsUnit.map _ (Pi.isUnit_iff.mpr fun i ↦ isUnit_cyclicMonomialMatrix (a i) (u i))

/-- A normalized gauge reducing a perturbed cyclic model to equal-slope
blocks. The two entries are the corrections to the identity gauge and
to the residual multiplier of the model, respectively. -/
structure IsSlopeReduction (c : ℚ) (e : U) (p : U × U) : Prop where
  gauge_mem : p.1 ∈ B(c)
  residual_mem : p.2 ∈ B(c)
  gauge_off : offSlope m a p.1 = p.1
  residual_diag : offSlope m a p.2 = 0
  gauge_unit : IsUnit (1 + p.1)
  residual_unit : IsUnit (1 + p.2)
  equation : gaugeDifference q ((1 + e) * D) ((1 + p.2) * D) (1 + p.1) = 0

/-- If the weight of the error exceeds the spread of slopes by a
positive margin, there is a unique normalized reduction to equal-slope
blocks with both corrections of at least that margin. -/
theorem existsUnique_isSlopeReduction
    {b c : ℚ} (hc : 0 < c) (hb : ∀ i j, (λₘ) j - (λₘ) i ≤ b)
    {e : U} (he : e ∈ B(c + b)) :
    ∃! p, IsSlopeReduction a u q c e p := by
  refine (existsUnique_congr ?_).mp (existsUnique_offSlope_correction a u q hc hb he)
  intro p
  rw [← gaugeDifference_eq_zero_iff_of_isUnit q (isUnit_blockDiagonal'_cyclicMonomialMatrix a u)]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun h ↦ ⟨h.gauge_mem, h.residual_mem, h.gauge_off, h.residual_diag,
      h.gauge_unit, h.residual_unit, h.equation⟩⟩

variable {a u q} {c d : ℚ}

/-- The transformed system has no couplings between distinct slopes. -/
theorem IsSlopeReduction.offSlope_eq_zero {e : U} {p : U × U}
    (h : IsSlopeReduction a u q c e p) : offSlope m a ((1 + p.2) * D) = 0 :=
  offSlope_one_add_mul_blockDiagonal' a h.residual_diag _

/-- A normalized reduction is also one at any weaker precision. -/
theorem IsSlopeReduction.mono {e : U} {p : U × U}
    (h : IsSlopeReduction a u q c e p) (hd : d ≤ c) :
    IsSlopeReduction a u q d e p :=
  ⟨blockCutoffs_antitone (fun _ _ ↦ hd) h.gauge_mem,
    blockCutoffs_antitone (fun _ _ ↦ hd) h.residual_mem, h.gauge_off, h.residual_diag,
    h.gauge_unit, h.residual_unit, h.equation⟩

/-- Changing the admissible cutoff does not change the gauge or the residual. -/
theorem IsSlopeReduction.eq {e : U} {p p' : U × U}
    (h : IsSlopeReduction a u q c e p)
    (h' : IsSlopeReduction a u q d e p') {b : ℚ} (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ i j, (λₘ) j - (λₘ) i ≤ b) (he : e ∈ B(min c d + b)) :
    p = p' :=
  (existsUnique_isSlopeReduction a u q (lt_min hc hd) hb he).unique
    (h.mono (min_le_left _ _)) (h'.mono (min_le_right _ _))

end TauCeti.LaurentSeries
