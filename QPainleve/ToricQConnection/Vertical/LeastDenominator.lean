/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.LeastDenominator
import QPainleve.Algebra.Ring.Units

/-! # Exact poles for one vertical shift -/

public section

open Polynomial Submodule

namespace QPainleve.ToricQConnection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
  {P : ι → ℤ → Submodule R M} {D : Module.End R M} {F : M ≃ₗ[R] M}
  {a : ι → ℤ} {q : Rˣ} {ξ : ι → R}

/-- A translate can lose one step at any number of labels. Its least
denominator has one factor at the crossed grade of each such label. -/
theorem mapsTo_shift_iff_prod_dvd {b : ι → ℤ → ℤ}
    (hp : ∀ i, Antitone (P i)) (hx : ∀ i, ⨆ n, P i n = ⊤)
    (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))
    (ha : ∀ i, -1 ≤ a i)
    (hc : ∀ i k, ∀ x ∈ P i k, D x - ((↑(q ^ b i k) : R) * ξ i) • x ∈ P i (k + 1))
    (l : ι → ℤ)
    (hs : ∀ i, a i = -1 → ∀ j, j ≠ i → ∀ k : ℤ, IsUnit (ξ j - (↑(q ^ k) : R) * ξ i))
    (hl : ∀ i, a i = -1 → FaithfulSMul R ((P i (l i - 1)).Subquotient (P i (l i))))
    (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ F.toLinearMap) (intersectionStep P l) (intersectionStep P l) ↔
      (∏ i with a i = -1, (X - C ((↑(q ^ b i (l i - 1)) : R) * ξ i))) ∣ p := by
  have he (i : ι) : (l + a) i < l i ↔ a i = -1 := by
    rw [Pi.add_apply]
    have := ha i
    omega
  rw [Module.End.mapsTo_iff_prod_dvd (k := l) hp hx (map_intersectionStep hf l)
    (fun i ↦ by rw [Pi.add_apply]; have := ha i; omega) hc
    (fun i hi j hj _ _ ↦ Units.isUnit_sub_of_orbit_separation (hs i ((he i).mp hi) j hj) _ _)
    (fun _ _ j hj hij ↦
      (Units.isUnit_sub_of_orbit_separation (hs j ((he j).mp hj) _ hij) _ _).isRegular)
    (fun i hi ↦ by
      have hi' := (he i).mp hi
      rw [Pi.add_apply, hi', ← sub_eq_add_neg, sub_add_cancel]
      exact hl i hi')]
  apply iff_of_eq
  congr 1
  apply Finset.prod_congr (by ext; simp only [Finset.mem_filter, he])
  intro i hi
  rw [Pi.add_apply, (Finset.mem_filter.mp hi).2, ← sub_eq_add_neg]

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
  rw [mapsTo_shift_iff_prod_dvd hp hx hf ha hc 0 hs (by simpa using hl)]
  apply iff_of_eq
  congr 1
  apply Finset.prod_congr rfl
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
  rw [mapsTo_shift_iff_prod_dvd hp hx ht (fun i ↦ neg_le_neg (ha i)) hc 0
    (by simpa using hs) (by simpa using hl)]
  simp only [Pi.neg_apply, neg_inj]
  apply iff_of_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

end Signed

end QPainleve.ToricQConnection
