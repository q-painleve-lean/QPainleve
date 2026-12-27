/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Denominator

/-!
# Denominators of vertical shifts

At a finite orbit only one sign contributes a pole in a given direction.
The n-th iterate reaches at most n steps below zero. Raising these steps
back to zero gives the factors at the corresponding translates of the center.
-/

public section

open Polynomial

namespace QPainleve.ToricQConnection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable {P : ι → ℤ → Submodule R M} {D : Module.End R M}

section Vertical

variable {a : ι → ℤ} {q : Rˣ} {ξ : ι → R}
  {F : M ≃ₗ[R] M} (ha : ∀ i, Antitone (P i)) (hs : ∀ i, a i = 1 ∨ a i = -1)
  (hf : ∀ i k x, F x ∈ P i (k + a i) ↔ x ∈ P i k)
  (hc : ∀ i (k : ℤ), ∀ x ∈ P i k,
    D x - ((↑(q ^ ((1 - a i) / 2 - a i * k)) : R) * ξ i) • x ∈ P i (k + 1))

variable [Fintype ι]

include ha hs hf hc

/-- Only negative labels contribute to a positive iterate. At depth k+1
the pole is at q^(-k) ξ. -/
theorem clear_forward (n : ℕ) {x : M} (hx : x ∈ ⨅ i, P i 0) :
    aeval D (∏ k ∈ Finset.range n, ∏ i with a i = -1,
      (X - C ((↑(q ^ (-(k : ℤ))) : R) * ξ i))) ((F.toLinearMap ^ n) x) ∈ ⨅ i, P i 0 := by
  have h := Module.End.clear_shift (T := F.toLinearMap) (a := a) ha
    (fun i ↦ by have := hs i; omega) (fun i k x ↦ (hf i k x).mpr) hc n hx
  convert h using 3
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_filter.mp hi).2]

/-- For inverse iterates positive labels contribute, starting at q ξ
and continuing through q^n ξ. -/
theorem clear_backward (n : ℕ) {x : M} (hx : x ∈ ⨅ i, P i 0) :
    aeval D (∏ k ∈ Finset.range n, ∏ i with a i = 1,
      (X - C ((↑(q ^ (k + 1)) : R) * ξ i))) ((F.symm.toLinearMap ^ n) x) ∈ ⨅ i, P i 0 := by
  have hb (i : ι) (k : ℤ) (y : M) (hy : y ∈ P i k) : F.symm y ∈ P i (k - a i) := by
    rw [← hf, F.apply_symm_apply, sub_add_cancel]
    exact hy
  have h := Module.End.clear_shift (T := F.symm.toLinearMap) (a := -a) ha
    (fun i ↦ by simp only [Pi.neg_apply]; have := hs i; omega)
    (fun i k y hy ↦ by simpa [sub_eq_add_neg] using hb i k y hy) hc n hx
  simp only [Pi.neg_apply, neg_inj] at h
  convert h using 3
  apply Finset.prod_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro i hi
  simp [(Finset.mem_filter.mp hi).2, ← zpow_natCast, add_comm]

end Vertical

/-- Recover the vertical X-eigenvalue from the action of the normalized
center on a single grade. For positive sign the center is ξ X⁻¹, and for
negative sign it is (q ξ)⁻¹ X. -/
theorem vertical_scalar_of_center {D : M ≃ₗ[R] M} {U V : Submodule R M}
    {a : ℤ} (ha : a = 1 ∨ a = -1) (q ξ : Rˣ) (k : ℤ)
    (hd : Set.MapsTo D V V)
    (hc : ∀ x ∈ U, (if a = 1 then (ξ : R) • D.symm x else
      (↑((q * ξ)⁻¹) : R) • D x) - (↑(q ^ k) : R) • x ∈ V)
    (x : M) (hx : x ∈ U) :
    D x - ((↑(q ^ ((1 - a) / 2 - a * k)) : R) * (ξ : R)) • x ∈ V := by
  rcases ha with rfl | rfl
  · have h := hd (hc x hx)
    simp only [↓reduceIte, map_sub, map_smul, LinearEquiv.apply_symm_apply,
      SetLike.mem_coe] at h
    have hh := V.smul_mem (↑((q ^ k)⁻¹) : R) (V.neg_mem h)
    rw [neg_sub, smul_sub, smul_smul, smul_smul, Units.inv_mul, one_smul] at hh
    simpa [zpow_neg] using hh
  · have h := V.smul_mem (↑(q * ξ) : R) (hc x hx)
    rw [ite_eq_right (by decide), smul_sub, smul_smul, smul_smul, Units.mul_inv, one_smul] at h
    have he : (1 - (-1 : ℤ)) / 2 - -1 * k = 1 + k := by omega
    simpa [he, zpow_add, mul_assoc, mul_comm, mul_left_comm] using h

end QPainleve.ToricQConnection
