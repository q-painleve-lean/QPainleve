/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.LeastDenominator
import QPainleve.Algebra.Module.Filtration.GradeRestriction
import QPainleve.Algebra.Ring.Units
import TauCeti.LinearAlgebra.Submodule.Filtration

/-! # Exact poles for one vertical shift -/

public section

open Polynomial Submodule Submodule.IntersectionStep

namespace QPainleve.ToricQConnection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
  {P : ι → ℤ → Submodule R M} {D : Module.End R M} {F : M ≃ₗ[R] M}
  {a : ι → ℤ} {q : Rˣ} {ξ : ι → R}

/-- Only labels losing a step contribute to the least denominator. At those
labels the grade at -1 must detect scalars, as it does for a line bundle.
Labels gaining steps need no separation from one another. -/
theorem vertical_mapsTo_iff_prod_dvd {T : M →ₗ[R] M} {e : ι → ℤ → R}
    (hp : ∀ i, Antitone (P i)) (hx : ∀ i, ⨆ n, P i n = ⊤)
    (ht : (intersectionStep P 0).map T = intersectionStep P a)
    (ha : ∀ i, -1 ≤ a i)
    (hc : ∀ i k, ∀ x ∈ P i k, D x - e i k • x ∈ P i (k + 1))
    (hs : ∀ i, a i < 0 → ∀ j, j ≠ i → ∀ m < a j, IsUnit (e j m - e i (-1)))
    (hr : {i | a i < 0}.Pairwise fun i j ↦ IsRegular (e i (-1) - e j (-1)))
    (hl : ∀ i, a i < 0 → FaithfulSMul R ((P i (-1)).Subquotient (P i 0))) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ T) (intersectionStep P 0) (intersectionStep P 0) ↔
      (∏ i with a i < 0, (X - C (e i (-1)))) ∣ p := by
  have he (i : ι) (hi : a i < 0) : a i = -1 := by have := ha i; omega
  apply Module.End.mapsTo_intersectionStep_iff_prod_dvd
    (e := fun i ↦ e i (-1)) hp _ ht
  · intro i _
    exact (mem_endPreserving R).mpr fun _ hx ↦
      D.le_comap_of_scalar (hp i (by omega : (0 : ℤ) ≤ 0 + 1)) _ (hc i 0) hx
  · intro i hi
    rw [he i hi]
    exact hc i (-1)
  · intro i hi y
    obtain ⟨x, hxy, _⟩ := exists_toGrade_eq hp hx hc a a i (fun _ _ ↦ le_rfl)
      (by rw [he i hi]; exact hs i hi) y
    exact ⟨x, hxy⟩
  · intro i hi
    rw [he i hi]
    exact hl i hi
  · exact hr
  · intro i
    change 0 ≤ a i + 1
    have := ha i
    omega

section Signed

variable (hp : ∀ i, Antitone (P i)) (hx : ∀ i, ⨆ n, P i n = ⊤)
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))
  (hc : ∀ i k, ∀ x ∈ P i k,
    D x - ((↑(q ^ ((1 - a i) / 2 - a i * k)) : R) * ξ i) • x ∈ P i (k + 1))

include hp hx hf hc

/-- The forward shift has exactly the factors at the negative centers. -/
theorem clear_forward_iff (ha : ∀ i, -1 ≤ a i)
    (hs : ∀ i, a i = -1 → ∀ j, j ≠ i → ∀ k : ℤ, IsUnit (ξ j - (↑(q ^ k) : R) * ξ i))
    (hl : ∀ i, a i = -1 → FaithfulSMul R ((P i (-1)).Subquotient (P i 0))) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ F.toLinearMap) (intersectionStep P 0) (intersectionStep P 0) ↔
      (∏ i with a i = -1, (X - C (ξ i))) ∣ p := by
  have he (i : ι) : a i < 0 ↔ a i = -1 := by have := ha i; omega
  have hm := map_intersectionStep hf 0
  rw [zero_add] at hm
  rw [vertical_mapsTo_iff_prod_dvd hp hx hm ha hc
    (fun i hi j hj _ _ ↦ Units.isUnit_sub_of_orbit_separation (hs i ((he i).mp hi) j hj) _ _)
    (fun _ _ j hj hij ↦
      (Units.isUnit_sub_of_orbit_separation (hs j ((he j).mp hj) _ hij) _ _).isRegular)
    (fun i hi ↦ hl i ((he i).mp hi))]
  apply iff_of_eq
  congr 1
  apply Finset.prod_congr (by ext; simp [he])
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

/-- In the inverse direction the factors are at the positive centers multiplied by q.
No lower bound on the degrees is needed here. -/
theorem clear_backward_iff (ha : ∀ i, a i ≤ 1)
    (hs : ∀ i, a i = 1 → ∀ j, j ≠ i → ∀ k : ℤ, IsUnit (ξ j - (↑(q ^ k) : R) * ξ i))
    (hl : ∀ i, a i = 1 → FaithfulSMul R ((P i (-1)).Subquotient (P i 0))) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ F.symm.toLinearMap) (intersectionStep P 0) (intersectionStep P 0) ↔
      (∏ i with a i = 1, (X - C ((q : R) * ξ i))) ∣ p := by
  have ht (i : ι) (k : ℤ) : (P i k).map F.symm.toLinearMap = P i (k + (-a) i) := by
    rw [map_symm_eq_iff, hf, Pi.neg_apply, neg_add_cancel_right]
  have he (i : ι) : (-a) i < 0 ↔ a i = 1 := by
    rw [Pi.neg_apply]
    have := ha i
    omega
  have hm := map_intersectionStep ht 0
  rw [zero_add] at hm
  rw [vertical_mapsTo_iff_prod_dvd hp hx hm (fun i ↦ neg_le_neg (ha i)) hc
    (fun i hi j hj _ _ ↦ Units.isUnit_sub_of_orbit_separation (hs i ((he i).mp hi) j hj) _ _)
    (fun _ _ j hj hij ↦
      (Units.isUnit_sub_of_orbit_separation (hs j ((he j).mp hj) _ hij) _ _).isRegular)
    (fun i hi ↦ hl i ((he i).mp hi))]
  apply iff_of_eq
  congr 1
  apply Finset.prod_congr (by ext; simp only [Finset.mem_filter, he])
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

end Signed

end QPainleve.ToricQConnection
