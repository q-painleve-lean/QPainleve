/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.EliminationOrder
public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.Degree

import TauCeti.LinearAlgebra.Matrix.Dual.Basic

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
/-- The pairing with a strict boundary ray records the two neighbors and the
self-intersection corrected by the number of centers on that ray. -/
theorem markedBoundaryMap_single_pairing_markedBoundaryMap (a : Φ.Ray → ℤ) (k : ZMod n) :
    B (R (Pi.single (u k) 1)) (R a) =
      a (u (k - 1)) + (Φ.rayBoundarySelfIntersection K hΦ (u k) -
        ↑(Finset.univ.filter fun j ↦ s j = u k).card) * a (u k) + a (u (k + 1)) := by
  let e := ZMod.finEquiv n
  have hd := Φ.markedBoundaryMap_single_pairing_eq_strictBoundaryRayDegree K hΦ hc b u s
    (e.symm ∘ u.symm ∘ s) (by simp [e]) hu (a ∘ u) (fun j ↦ -a (s j)) (e.symm k)
  simp only [QPainleve.strictBoundaryRayDegree_apply, e, RingEquiv.apply_symm_apply,
    Function.comp_apply, (ZMod.finEquiv n).symm.injective.eq_iff, u.symm_apply_eq,
    Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at hd
  have he : (∑ j ∈ Finset.univ.filter (fun j ↦ s j = u k), -a (s j)) =
      -(↑(Finset.univ.filter fun j ↦ s j = u k).card * a (u k)) := by
    rw [Finset.sum_neg_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [markedBoundaryMap_apply K hΦ s a, hd, he]
  ring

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
    conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
    simp only [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hdeg := markedBoundaryMap_single_pairing_markedBoundaryMap K hΦ hc b u s hu
  refine ⟨fun j ↦ hw (u j), ?_, ?_, ?_⟩
  · intro j k hjk
    rw [hdeg, Pi.single_eq_of_ne (u.injective.ne hjk), mul_zero, add_zero]
    simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]
    split_ifs <;> decide
  · intro j
    have hne (k) : u k ≠ u (k + 1) := by
      intro hk
      have hh := (hu k).1
      rw [hk, b.detDualEquiv_self] at hh
      contradiction
    have hp := hne (j - 1)
    rw [sub_add_cancel] at hp
    have hsum := hdeg (fun _ ↦ 1) j
    rw [he (fun _ ↦ 1), map_sum] at hsum
    rw [hdeg, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (hne j).symm, Pi.single_eq_same]
    simp only [one_smul, D] at hsum
    exact ⟨1, by omega⟩
  · intro j
    have hd := hdeg w j
    rw [he w, map_sum] at hd
    simpa only [map_smul, smul_eq_mul, D, Function.comp_apply, hnull] using hd

open Classical in
/-- In a positively null-weighted boundary, the total exceptional coordinate
at every label of weight one is fixed under any legal boundary contractions.
This includes the intermediate projection after each prefix. -/
theorem projectOffNegOnes_exceptional_eq_self_of_weight_one [DecidableEq ι]
    {w : ZMod n → ℤ}
    (hw : (B).HasPositiveNullWeights (fun j ↦ R (Pi.single (u j) 1)) w)
    (t : ι) (ht : w (u.symm (s t)) = 1) (l : List (ZMod n))
    (hl : ∀ c ∈ (B).orthogonalizeNegOnes (l.map fun j ↦ R (Pi.single (u j) 1)),
      B c c = -1) :
    (B).projectOffNegOnes (l.map fun j ↦ R (Pi.single (u j) 1)) (0, Pi.single t 1) =
      (0, Pi.single t 1) := by
  have hsymm : (B).IsSymm := by
    refine BilinForm.isSymm_prod_iff.mpr
      ⟨⟨fun x y ↦ ?_⟩, TauCeti.isSymm_dotProductBilin.neg⟩
    simp only [Chow.intersectionBilinForm_apply, Chow.classIntersectionNumber_comm]
  have hnot := BilinForm.notMem_of_min_weight_of_square_neg_one hsymm hw
    (i := u.symm (s t)) (fun j ↦ by rw [ht]; exact hw.pos j) hl
  apply BilinForm.projectOffNegOnes_eq_self_of_mem_orthogonal
  intro x hx
  refine (Submodule.span_le (p := LinearMap.ker ((B) (0, Pi.single t 1)))).mpr ?_ hx
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have he : s t ≠ u j := fun h ↦ hnot (by rwa [h, u.symm_apply_apply])
  simp [LinearMap.mem_ker, BilinForm.prod_apply, markedBoundaryMap_apply,
    dotProductBilin_apply_apply, single_dotProduct, Pi.single_eq_of_ne he]

end TauCeti.Toric.Fan
