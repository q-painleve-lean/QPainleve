/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Data.Matrix.Block.Projection
import QPainleve.Data.Matrix.Block.Bijection
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Block.Weights
import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Block.Diagonal

/-!
# Twisted differences between blocks of distinct slopes

Projecting away the equal-slope blocks before twisted conjugation makes the
difference operator the identity on those blocks. Thus neither primitivity
nor a nonresonance test is needed to invert the difference.
-/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} (m : ι → ℕ)

local notation "I" => (Σ i, ZMod (m i))

variable {m} (a : ι → ℤ)

local notation "λₘ" => fun i ↦ (a i : ℚ) / m i

/-- Removing all blocks with equal labels preserves every system of block cutoffs. -/
theorem noncompactPart_mem_blockCutoffs {S V : Type*} [Semiring S] [AddCommMonoid V] [Module S V]
    {L : Type*} [DecidableEq L] (s : ι → L)
    {d : ι → ι → ℚ} {X : Matrix I I (HahnSeries ℤ V)} (hx : X ∈ blockCutoffs S V m d) :
    noncompactPart (s ∘ Sigma.fst) X ∈ blockCutoffs S V m d := by
  rw [mem_blockCutoffs_iff] at hx ⊢
  intro i j
  rw [submatrix_noncompactPart]
  split
  · exact Submodule.zero_mem _
  · exact hx i j

variable {R : Type*} [CommRing R] [∀ i, NeZero (m i)] [Fintype ι] [DecidableEq ι]
    (u : ∀ i, ZMod (m i) → Rˣ) (q : Rˣ) (d : ι → ι → ℚ)

local notation "D" => blockDiagonal' (fun i ↦ cyclicMonomialMatrix (a i) (u i))

/-- Solve the twisted difference between distinct slopes while passing the
equal-slope blocks through unchanged. The cutoff loss is the negative part
of the slope gap on each block. -/
theorem bijOn_sub_cyclic_conjugation_noncompactPart :
    Set.BijOn (fun X : Matrix I I R⸨X⸩ ↦
      X - D * (noncompactPart (λₘ ∘ Sigma.fst) X).map (rescale q) * D⁻¹)
      (blockCutoffs R R m d) (blockCutoffs R R m fun i j ↦
        d i j + min 0 ((a i : ℚ) / m i - (a j : ℚ) / m j)) := by
  rw [coe_blockCutoffs, coe_blockCutoffs]
  apply Matrix.bijOn_of_submatrix
    (f := fun i j X ↦ X - cyclicMatrixShift (a i) (a j) (u i) (u j) q
      (if (a i : ℚ) / m i = (a j : ℚ) / m j then 0 else X))
  · intro X i j
    simp only [submatrix_sub, Pi.sub_apply, submatrix_cyclic_conjugation, submatrix_noncompactPart]
  · intro i j
    by_cases h : (a i : ℚ) / m i = (a j : ℚ) / m j
    · simp only [h, ↓reduceIte, map_zero, sub_zero, sub_self, min_self, add_zero]
      exact Set.bijOn_id _
    · simpa only [ite_eq_right h, cyclicMatrixShift_apply] using
        bijOn_sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv (a i) (a j) (u i) (u j) q h (d i j)

end TauCeti.LaurentSeries
