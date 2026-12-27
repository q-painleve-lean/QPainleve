/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.EliminationOrder
public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.Degree

import Mathlib.Algebra.BigOperators.Pi

/-!
# Choosing contractions of a marked toric boundary

A positive solution of the boundary recurrence gives positive null weights for
the strict classes in the internal blowup marking. Hence the complete contraction
orders are permutations of one another and act identically on all marked classes.
-/

public section

open LinearMap (BilinForm)
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan

universe u

variable (K : Type u) [Field K] {N : Type u} {V ι : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] [Fintype ι]
  [(Φ.finiteFanScheme K).IsProjectiveOver K]
  [SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme K) ↘ Spec (CommRingCat.of K))]
  (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
  {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray) (s : ι → Φ.Ray)
  (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
    ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)

local notation "A" => Chow.intersectionBilinForm K (Φ.finiteFanScheme K)
local notation "B" => BilinForm.prod A (-(dotProductBilin ℤ ℤ : BilinForm ℤ (ι → ℤ)))
local notation "R" => markedBoundaryMap K hΦ s

include hu hc in
open Classical in
/-- Positive boundary weights solving the strict self-intersection recurrence
give the hypotheses for disjointness and order independence of contractions.
The theorem applies to any finite collection of internal labels. -/
theorem hasPositiveNullWeights_markedBoundaryMap (w : Φ.Ray → ℤ) (hw : ∀ ρ, 0 < w ρ)
    (hnull : ∀ k, w (u (k - 1)) + (Φ.rayBoundarySelfIntersection K hΦ (u k) -
      ↑(Finset.univ.filter fun j ↦ s j = u k).card) * w (u k) + w (u (k + 1)) = 0) :
    (B).HasPositiveNullWeights (fun j ↦ R (Pi.single (u j) 1)) (w ∘ u) := by
  let : Fintype Φ.Ray := .ofEquiv _ u
  let D := fun j ↦ R (Pi.single (u j) 1)
  have he (a : Φ.Ray → ℤ) : R a = ∑ j, a (u j) • D j := by
    rw [Equiv.sum_comp u (fun ρ ↦ a ρ • R (Pi.single ρ 1))]
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    simp only [map_smul]
  have hdeg := markedBoundaryMap_single_pairing_markedBoundaryMap K hΦ hc b u s hu
  refine ⟨fun j ↦ hw (u j), ?_, ?_, ?_⟩
  · intro j k hjk
    rw [hdeg, Pi.single_eq_of_ne (u.injective.ne hjk), mul_zero, add_zero]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]
    split_ifs <;> decide
  · intro j
    have hneighbors : u (j - 1) = u j ↔ u (j + 1) = u j := by
      rw [u.injective.eq_iff, u.injective.eq_iff, sub_eq_iff_eq_add, eq_comm]
    have hsum := hdeg (fun _ ↦ 1) j
    rw [he (fun _ ↦ 1), map_sum] at hsum
    simp only [one_smul, D] at hsum
    rw [hdeg, Pi.single_eq_same]
    simp only [Pi.single_apply, hneighbors, mul_one]
    exact ⟨if u (j + 1) = u j then 0 else 1, by split_ifs <;> omega⟩
  · intro j
    have hd := hdeg w j
    rw [he w, map_sum] at hd
    simpa only [map_smul, smul_eq_mul, D, Function.comp_apply, hnull] using hd

open Classical in
/-- Contracting strict boundary rays that avoid the center of a label fixes
its total exceptional class, even without any assumptions on their squares. -/
theorem projectOffNegOnes_exceptional_eq_self_of_notMem [DecidableEq ι]
    (t : ι) (l : List Φ.Ray) (hnot : s t ∉ l) :
    (B).projectOffNegOnes (l.map fun ρ ↦ R (Pi.single ρ 1)) (0, Pi.single t 1) =
      (0, Pi.single t 1) := by
  apply BilinForm.projectOffNegOnes_eq_self_of_mem_orthogonal
  refine Submodule.mem_orthogonalBilin_span.mpr fun y hy ↦ ?_
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hy
  have he : s t ≠ ρ := fun h ↦ hnot (h.symm ▸ hρ)
  simp [BilinForm.prod_apply, markedBoundaryMap_apply,
    dotProductBilin_apply_apply, single_dotProduct, Pi.single_eq_of_ne he]

open Classical in
/-- A legal contraction order fixes an exceptional coordinate exactly when it
avoids the ray through the corresponding center. -/
theorem projectOffNegOnes_exceptional_eq_self_iff_notMem [DecidableEq ι]
    (t : ι) (l : List Φ.Ray)
    (hl : ∀ c ∈ (B).orthogonalizeNegOnes (l.map fun ρ ↦ R (Pi.single ρ 1)), B c c = -1) :
    (B).projectOffNegOnes (l.map fun ρ ↦ R (Pi.single ρ 1)) (0, Pi.single t 1) =
      (0, Pi.single t 1) ↔ s t ∉ l := by
  refine ⟨?_, projectOffNegOnes_exceptional_eq_self_of_notMem K hΦ s t l⟩
  intro h ht
  have hsymm : (B).IsSymm :=
    Chow.isSymm_intersectionBilinForm_prod_neg_dotProductBilin K (Φ.finiteFanScheme K)
  have H := ((B).isProj_projectOffNegOnes hsymm.isRefl _ hl).map_mem (0, Pi.single t 1)
  rw [h] at H
  have hh := BilinForm.mem_orthogonal_iff.mp H (R (Pi.single (s t) 1))
    (Submodule.subset_span (List.mem_map.mpr ⟨s t, ht, rfl⟩))
  simp [BilinForm.prod_apply, markedBoundaryMap_apply, dotProductBilin_apply_apply,
    dotProduct_single] at hh

open Classical in
/-- Every legal order fixes the total exceptional coordinate at each label of
minimum weight. In particular this holds at all labels of weight one. -/
theorem projectOffNegOnes_exceptional_eq_self_of_min_weight [DecidableEq ι]
    {w : ZMod n → ℤ}
    (hw : (B).HasPositiveNullWeights (fun j ↦ R (Pi.single (u j) 1)) w)
    (t : ι) (ht : ∀ j, w (u.symm (s t)) ≤ w j) (l : List (ZMod n))
    (hl : ∀ c ∈ (B).orthogonalizeNegOnes (l.map fun j ↦ R (Pi.single (u j) 1)),
      B c c = -1) :
    (B).projectOffNegOnes (l.map fun j ↦ R (Pi.single (u j) 1)) (0, Pi.single t 1) =
      (0, Pi.single t 1) := by
  have hsymm : (B).IsSymm :=
    Chow.isSymm_intersectionBilinForm_prod_neg_dotProductBilin K (Φ.finiteFanScheme K)
  have hnot := BilinForm.notMem_of_min_weight_of_square_neg_one hsymm hw ht hl
  have h : s t ∉ l.map u := by
    intro hm
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
    exact hnot (by rwa [← he, u.symm_apply_apply])
  simpa only [List.map_map, Function.comp_def] using
    projectOffNegOnes_exceptional_eq_self_of_notMem K hΦ s t (l.map u) h

end TauCeti.Toric.Fan
