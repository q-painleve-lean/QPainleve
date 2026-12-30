/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Block.OffSlope
import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Weighted
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # Reduction of high-order errors to equal-slope blocks -/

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

/-- Split the error into a change of basis and a residual error
supported on pairs of equal slopes. No nonresonance hypothesis is needed. -/
theorem existsUnique_noncompactPart_correction
    {b c : ℚ} (hc : 0 < c) (hb : ∀ i j, (λₘ) j - (λₘ) i ≤ b)
    {e : U} (he : e ∈ B(c + b)) :
    ∃! p : U × U, p.1 ∈ B(c) ∧ p.2 ∈ B(c) ∧
      noncompactPart (λₘ ∘ Sigma.fst) p.1 = p.1 ∧ noncompactPart (λₘ ∘ Sigma.fst) p.2 = 0 ∧
      IsUnit (1 + p.1) ∧ IsUnit (1 + p.2) ∧
      (1 + p.1) * (1 + p.2) = (1 + e) * (1 + D * p.1.map (rescale q) * D⁻¹) := by
  let l (i j : ι) := -min 0 ((λₘ) i - (λₘ) j)
  let r := cyclicBlockOffset m
  let w (p : I × I) := r p.1 - r p.2 + l p.1.1 p.2.1
  let P : (U) →+ (U) :=
    { toFun := noncompactPart (λₘ ∘ Sigma.fst)
      map_zero' := noncompactPart_zero _
      map_add' := noncompactPart_add _ }
  let T : (U) →+ (U) :=
    ((mulRightLinearMap I R D⁻¹).comp
      ((mulLeftLinearMap I R D).comp (rescale q).toLinearMap.mapMatrix)).toAddMonoidHom
  have hw (p : I × I) : r p.1 - r p.2 ≤ w p ∧ w p ≤ r p.1 - r p.2 + b := by
    refine ⟨le_add_of_nonneg_right (neg_nonneg.mpr (min_le_left _ _)), add_le_add_right ?_ _⟩
    unfold l
    rw [neg_le]
    exact le_min (neg_nonpos.mpr (by simpa using hb p.1.1 p.1.1))
      (neg_le.mpr (by rw [neg_sub]; exact hb _ _))
  rw [blockCutoffs_const_eq_weightedMatrixLattice] at he ⊢
  refine existsUnique_weighted_projected_gauge_correction r w hc hw P T he
    ?_ (fun _ _ ↦ noncompactPart_noncompactPart _ _) ?_
  · intro d _ X hx
    unfold r at hx ⊢
    rw [← blockCutoffs_const_eq_weightedMatrixLattice] at hx ⊢
    exact noncompactPart_mem_blockCutoffs λₘ hx
  · intro d _
    unfold w r
    rw [← blockCutoffs_const_eq_weightedMatrixLattice, ← blockCutoffs_eq_weightedMatrixLattice]
    simp only [l, sub_neg_eq_add]
    exact bijOn_sub_cyclic_conjugation_noncompactPart a u q (fun _ _ ↦ d)

end TauCeti.LaurentSeries
