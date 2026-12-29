/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Slope.Reduction
import QPainleve.Data.Matrix.Block.Diagonal
import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Frame

/-! # Exact reduction starting from an approximate frame -/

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

variable {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n R⸨X⸩} {N M : ℤ}

/-- The normalized reduction of the frame error is exactly a pair
of corrections solving the original gauge equation. No order bounds
on the frame or the error are needed for this equivalence. -/
theorem isSlopeReduction_iff_of_frame {G : Matrix n I R⸨X⸩} {H : Matrix I n R⸨X⸩}
    (hl : H * G = 1) (hr : G * H = 1) {c : ℚ} (p : U × U) :
    IsSlopeReduction a u q c (H * A * G.map (rescale q) * D⁻¹ - 1) p ↔
      p.1 ∈ B(c) ∧ p.2 ∈ B(c) ∧
      noncompactPart (λₘ ∘ Sigma.fst) p.1 = p.1 ∧ noncompactPart (λₘ ∘ Sigma.fst) p.2 = 0 ∧
      IsUnit (1 + p.1) ∧ IsUnit (1 + p.2) ∧
      gaugeDifference q A ((1 + p.2) * D) (G * (1 + p.1)) = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_blockDiagonal' _ fun i ↦ isUnit_cyclicMonomialMatrix (a i) (u i))
  rw [isSlopeReduction_iff, gaugeDifference_mul_eq_zero_iff_of_frame q A hl hr,
    add_sub_cancel, Matrix.mul_assoc _ D⁻¹ D, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- Correct a frame known modulo order `N` to an exact gauge to a
system with no terms between different slopes. The input precision
pays for the pole of the inverse model, the spread of slopes, and the
change from ordinary to weighted order. -/
theorem existsUnique_gaugeDifference_eq_zero_of_mem_of_slope_gap
    {b c : ℚ} (hc : 0 < c) (hb : ∀ i j, (λₘ) j - (λₘ) i ≤ b)
    (hN : c + b + 1 ≤ ((N - M : ℤ) : ℚ))
    {G : Matrix n I R⸨X⸩} {H : Matrix I n R⸨X⸩}
    (hg : gaugeDifference q A D G ∈ (lattice R R N).matrix)
    (hh : H ∈ (lattice R R 0).matrix) (hl : H * G = 1) (hr : G * H = 1)
    (hu : D⁻¹ ∈ (lattice R R (-M)).matrix) :
    ∃! p : U × U, p.1 ∈ B(c) ∧ p.2 ∈ B(c) ∧
      noncompactPart (λₘ ∘ Sigma.fst) p.1 = p.1 ∧ noncompactPart (λₘ ∘ Sigma.fst) p.2 = 0 ∧
      IsUnit (1 + p.1) ∧ IsUnit (1 + p.2) ∧
      gaugeDifference q A ((1 + p.2) * D) (G * (1 + p.1)) = 0 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_blockDiagonal' _ fun i ↦ isUnit_cyclicMonomialMatrix (a i) (u i))
  have he := gauge_error_mem hg hh hl hu (Matrix.mul_nonsing_inv _ hd)
  have hw := matrix_lattice_le_blockCutoffs_const m R R hN he
  exact (existsUnique_congr (isSlopeReduction_iff_of_frame a u q hl hr)).mp
    (existsUnique_isSlopeReduction a u q hc hb hw)

/-- For any prescribed ordinary precision on the two corrections, all
sufficiently accurate approximate frames admit an exact gauge to a
system with no terms between distinct slopes. The threshold is chosen
before the input matrix and the approximate frame. -/
theorem eventually_exists_gaugeDifference_eq_zero_noncompactPart
    (t : ℤ) :
    ∀ᶠ N : ℤ in Filter.atTop, ∀ {A : Matrix n n R⸨X⸩}
      {G : Matrix n I R⸨X⸩} {H : Matrix I n R⸨X⸩},
      gaugeDifference q A D G ∈ (lattice R R N).matrix →
      H ∈ (lattice R R 0).matrix → H * G = 1 → G * H = 1 →
      ∃ v w : U, v ∈ (lattice R R t).matrix ∧ w ∈ (lattice R R t).matrix ∧
        noncompactPart (λₘ ∘ Sigma.fst) v = v ∧ noncompactPart (λₘ ∘ Sigma.fst) w = 0 ∧
        IsUnit (1 + v) ∧ IsUnit (1 + w) ∧
        noncompactPart (λₘ ∘ Sigma.fst) ((1 + w) * D) = 0 ∧
        gaugeDifference q A ((1 + w) * D) (G * (1 + v)) = 0 := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun p : ι × ι ↦ (λₘ) p.2 - (λₘ) p.1)).bddAbove
  obtain ⟨k, hk⟩ := exists_forall_mem_lattice R (fun p : I × I ↦ D⁻¹ p.1 p.2)
  have hu : D⁻¹ ∈ (lattice R R (- -k)).matrix := by
    rw [neg_neg]
    exact fun i j ↦ hk (i, j)
  let c : ℚ := max 1 t
  have hc : 0 < c := lt_max_of_lt_left zero_lt_one
  have hd : B(c) ≤ (lattice R R t).matrix :=
    (blockCutoffs_const_le_matrix_lattice m R R c).trans
      (fun X hx i j ↦ lattice_antitone (Int.le_floor.mpr (le_max_right _ _)) (hx i j))
  filter_upwards [Filter.eventually_ge_atTop (⌈c + b + 1⌉ - k)] with N hN A G H hg hh hl hr
  obtain ⟨p, ⟨hv, hw, hv', hw', huv, huw, hA⟩, -⟩ :=
    existsUnique_gaugeDifference_eq_zero_of_mem_of_slope_gap a u q hc
      (fun i j ↦ hb (Set.mem_range_self (i, j))) (Int.ceil_le.mp (by lia)) hg hh hl hr hu
  exact ⟨p.1, p.2, hd hv, hd hw, hv', hw', huv, huw,
    by simp [noncompactPart_add, hw'], hA⟩

end TauCeti.LaurentSeries
