/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.ChargeKernel
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.SelfIntersection
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Orthogonal
import QPainleve.LinearAlgebra.BilinearForm.PositiveCoefficients
import QPainleve.LinearAlgebra.BilinearForm.Prod
import QPainleve.LinearAlgebra.BilinearForm.Orthogonal
import QPainleve.LinearAlgebra.PerfectPairing.Neg
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Rationality
import TauCeti.Data.ZMod.Induction

/-!
# Positive boundary coefficients of a radical class

The charge kernel identifies with the orthogonal of the marked boundary.
A class there pairs to zero with every relation precisely when a nonzero multiple
is supported on the boundary. Its coefficients at the labeled rays are the
charge coordinates scaled by that same integer. If these charges are positive,
the Hodge index theorem on the original toric surface forces positivity at every ray.
-/

public section

open LinearMap (BilinForm)
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] [Fintype ι]

variable (K : Type u) [Field K] [IsAlgClosed K]
  [(Φ.finiteFanScheme K).IsProjectiveOver K]
  [SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme K) ↘ Spec (CommRingCat.of K))]
  (hΦ : Φ.IsRegular) (s : ι → Φ.Ray)

local notation "X" => (Φ.finiteFanScheme K)
local notation "A" => Chow.intersectionBilinForm K X
local notation "R" => Φ.rayChartDivisorToPicard K hΦ
local notation "M" => LinearMap.range (markedBoundaryMap K hΦ s)
local notation "B" => BilinForm.prod A (-(dotProductBilin ℤ ℤ : BilinForm ℤ (ι → ℤ)))

variable {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
  (hu : ∀ j, ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)

include hu in
open Classical in
/-- A boundary combination of positive square and nonnegative toric degrees has
positive coefficients if every ray of positive degree already has positive weight. -/
theorem pos_ray_coeff_of_positive_square (hrank : Module.finrank ℤ N = 2)
    (a : Φ.Ray → ℤ)
    (hdeg : ∀ ρ, 0 ≤ A (R (Pi.single ρ 1)) (R a))
    (hpos : ∀ ρ, 0 < A (R (Pi.single ρ 1)) (R a) → 0 < a ρ)
    (hsq : 0 < A (R a) (R a)) : ∀ ρ, 0 < a ρ := by
  let : Fintype Φ.Ray := .ofEquiv _ u
  let D := fun ρ ↦ R (Pi.single ρ 1)
  have he : R a = ∑ ρ, a ρ • D ρ := by
    conv_lhs => rw [← Finset.univ_sum_single a, map_sum]
    simp [D]
  have hsq' := hsq
  rw [he] at hdeg hpos hsq
  have hex : ∃ ρ, 0 < a ρ := by
    by_contra! h
    apply hsq.not_ge
    rw [BilinForm.sum_left]
    exact Finset.sum_nonpos fun ρ _ ↦ by
      rw [BilinForm.smul_left]
      exact mul_nonpos_of_nonpos_of_nonneg (h ρ) (hdeg ρ)
  apply BilinForm.pos_coeff_of_connected_of_nonneg_pairings (D := D) _ _ hdeg hpos hex
  · intro x hx hxx ρ
    rw [← he] at hx
    have hx0 : x = 0 := by
      by_contra hne
      exact hxx.not_gt (Chow.intersectionBilinForm_neg_of_orthogonal_of_pos K X hsq' hx hne)
    rw [hx0, map_zero]
  · intro ρ τ hne
    rw [Φ.intersectionBilinForm_rayChartDivisorToPicard_single_single K hΦ hrank, ite_eq_right hne]
    split <;> simp
  · intro S hS hS'
    have hm : (u ⁻¹' S).Nonempty := hS.preimage u.surjective
    have hm' : u ⁻¹' S ≠ Set.univ := by
      intro he
      apply hS'
      rw [Set.preimage_eq_univ_iff, u.range_eq_univ, Set.univ_subset_iff] at he
      exact he
    obtain ⟨j, hj, hj'⟩ := ZMod.exists_mem_add_one_notMem hm hm'
    refine ⟨u j, hj, u (j + 1), hj', ?_⟩
    have hne : u j ≠ u (j + 1) := by
      exact fun he ↦ hj' (show u (j + 1) ∈ S from he ▸ (show u j ∈ S from hj))
    rw [Φ.intersectionBilinForm_rayChartDivisorToPicard_single_single K hΦ hrank, ite_eq_right hne,
      ite_eq_left (hu j)]
    exact zero_lt_one

include hu in
open Classical in
/-- If a radical class has positive charges, then a positive multiple is an
integral combination of strict boundary classes with every coefficient positive.
On each labeled ray its coefficient equals the charge times the same multiplier. -/
theorem exists_pos_boundary_multiple_of_mem_radical [Nonempty ι]
    (hrank : Module.finrank ℤ N = 2)
    (y : (B).orthogonal M) (hy : ∀ j, 0 < -y.val.2 j)
    (hrad : ∀ z : (B).orthogonal M, B y.val z.val = 0) :
    ∃ (m : ℤ) (c : Φ.Ray → ℤ), 0 < m ∧ markedBoundaryMap K hΦ s c = m • y.val ∧
      (∀ j, c (s j) = m * (-y.val.2 j)) ∧ ∀ ρ, 0 < c ρ := by
  let : Module.Finite ℤ (Additive (LineBundleClass X)) := (X).finite_picard_of_isRationalOver K
  let : (A).IsPerfPair := Chow.isPerfPair_intersectionBilinForm_of_isRationalOver K X
  have hm : y.val ∈ (B).flip.orthogonal ((B).orthogonal M) :=
    BilinForm.mem_orthogonal_iff.mpr fun z hz ↦ hrad ⟨z, hz⟩
  obtain ⟨m, c, hm, hc⟩ :=
    ((B).mem_flip_orthogonal_orthogonal_range_iff
      (LinearMap.IsPerfPair.separatingLeft inferInstance)
      (markedBoundaryMap K hΦ s)).mp hm
  have hlabel (j) : c (s j) = m * (-y.val.2 j) := by
    have h := congrArg (fun q ↦ q.2 j) hc
    simpa [mul_neg] using congrArg Neg.neg h
  have hp (j) : 0 < c (s j) := hlabel j ▸ mul_pos hm (hy j)
  refine ⟨m, c, hm, hc, hlabel, ?_⟩
  have ho : markedBoundaryMap K hΦ s c ∈ (B).orthogonal M := by
    rw [hc]
    exact Submodule.smul_mem _ _ y.property
  have hd (a : Φ.Ray → ℤ) : A (R a) (R c) = ∑ j, a (s j) * c (s j) := by
    simpa using markedBoundary_orthogonal_fst_pairing K hΦ s A ⟨_, ho⟩ a
  apply pos_ray_coeff_of_positive_square K hΦ u hu hrank c
  · intro ρ
    rw [hd]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
      ((Pi.single_nonneg.mpr zero_le_one : (0 : Φ.Ray → ℤ) ≤ Pi.single ρ 1) (s j)) (hp j).le
  · intro ρ hρ
    by_contra! h
    have hne (j) : s j ≠ ρ := fun he ↦ (hp j).not_ge (he.symm ▸ h)
    rw [hd] at hρ
    apply hρ.ne'
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.single_eq_of_ne (hne j), zero_mul]
  · rw [hd]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hp j) (hp j)) Finset.univ_nonempty

open Classical in
/-- The strict boundary cycle of any smooth complete fan carries a positive
null weighting if a radical relation has positive charges. This gives the
recurrence including incidences of unlabeled rays. -/
theorem exists_pos_boundary_weights_of_mem_radical [Nonempty ι]
    (b : Module.Basis (Fin 2) ℤ N) (hc : Φ.IsComplete)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (y : (B).orthogonal M) (hy : ∀ j, 0 < -y.val.2 j)
    (hrad : ∀ z : (B).orthogonal M, B y.val z.val = 0) :
    ∃ (m : ℤ) (c : Φ.Ray → ℤ), 0 < m ∧ markedBoundaryMap K hΦ s c = m • y.val ∧
      (∀ ρ, 0 < c ρ) ∧
      (∀ j, c (s j) = m * (-y.val.2 j)) ∧
      ∀ k, c (u (k - 1)) + (Φ.rayBoundarySelfIntersection K hΦ (u k) -
        ↑(Finset.univ.filter fun j ↦ s j = u k).card) * c (u k) + c (u (k + 1)) = 0 := by
  have hrank : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨m, c, hm, he, hj, hp⟩ :=
    exists_pos_boundary_multiple_of_mem_radical K hΦ s u (fun j ↦ (hu j).2) hrank y hy hrad
  refine ⟨m, c, hm, he, hp, hj, ?_⟩
  intro k
  have ho : markedBoundaryMap K hΦ s c ∈ (B).orthogonal M := by
    rw [he]
    exact Submodule.smul_mem _ _ y.property
  have ht := BilinForm.mem_orthogonal_iff.mp ho
    (markedBoundaryMap K hΦ s (Pi.single (u k) 1)) (LinearMap.mem_range_self _ _)
  have hprev := hu (k - 1)
  rw [sub_add_cancel] at hprev
  rw [markedBoundaryMap_single_pairing, markedBoundaryMap_apply,
    Φ.intersectionBilinForm_rayChartDivisorToPicard_single K hΦ b hc c hprev (hu k)] at ht
  have he' : (∑ j ∈ Finset.univ.filter (fun j ↦ s j = u k), -c (s j)) =
      -(↑(Finset.univ.filter fun j ↦ s j = u k).card * c (u k)) := by
    rw [Finset.sum_neg_distrib, ← nsmul_eq_mul, neg_inj]
    exact Finset.sum_eq_card_nsmul fun j hj ↦ congrArg c (Finset.mem_filter.mp hj).2
  rw [he'] at ht
  rw [sub_mul]
  linear_combination ht

end TauCeti.Toric.Fan
