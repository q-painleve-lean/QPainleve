/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Denominator
import Mathlib.Algebra.Polynomial.Div
import TauCeti.LinearAlgebra.Submodule.Filtration
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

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

/-- Relax exactly the specified set of lower bounds by n steps. -/
noncomputable def relaxed (P : ι → ℤ → Submodule R M) (s : Finset ι) (n : ℕ) (i : ι) :
    Submodule R M := by
  classical
  exact P i (if i ∈ s then -(n : ℤ) else 0)

variable {P : ι → ℤ → Submodule R M} {s : Finset ι} {D T : Module.End R M}
  {e : ι → ℕ → R}

@[simp] theorem relaxed_zero (P : ι → ℤ → Submodule R M) (s : Finset ι) (i : ι) :
    relaxed P s 0 i = P i 0 := by simp [relaxed]

/-- Iteration of a shift can introduce poles only where the shift is negative. -/
theorem iterate_mem_relaxed (ht : ∀ i ∈ s, ∀ k : ℤ, ∀ x ∈ P i k, T x ∈ P i (k - 1))
    (ht' : ∀ i ∉ s, ∀ x ∈ P i 0, T x ∈ P i 0) {x : M}
    (hx : x ∈ ⨅ i, P i 0) (n : ℕ) :
    (T ^ n) x ∈ ⨅ i, relaxed P s n i := by
  have he (n : ℕ) : (⨅ i, relaxed P s n i).map T ≤ ⨅ i, relaxed P s (n + 1) i := by
    rintro _ ⟨y, ih, rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro i
    have h := (Submodule.mem_iInf _).mp ih i
    by_cases hi : i ∈ s
    · simp [relaxed, hi] at h ⊢
      simpa only [sub_eq_add_neg, add_comm] using ht i hi _ _ h
    · simp only [relaxed, ite_eq_right hi] at h ⊢
      exact ht' i hi _ h
  simpa only [zero_add] using Module.End.pow_apply_mem_of_map_le
    (F := fun m ↦ ⨅ i, relaxed P s m i) he (m := 0) (y := x) (by simpa using hx) n

/-- Clear all negative degrees in a finite collection of filtrations.
The factors are indexed by depth, starting with the degree -1 quotient. -/
theorem clear_relaxed (ha : ∀ i, Antitone (P i))
    (hd : ∀ i ∉ s, D ∈ (P i 0).endPreserving R)
    (hc : ∀ i ∈ s, ∀ k : ℕ, ∀ x ∈ P i (-(k : ℤ) - 1), D x - e i k • x ∈ P i (-k))
    (n : ℕ) {x : M} (hx : x ∈ ⨅ i, relaxed P s n i) :
    aeval D (∏ k ∈ Finset.range n, ∏ i ∈ s, (X - C (e i k))) x ∈ ⨅ i, P i 0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Finset.prod_range_succ, map_mul, mul_apply_eq_comp]
    apply ih
    have hl (i) : relaxed P s n i ≤ relaxed P s (n + 1) i := by
      unfold relaxed
      apply ha i
      split <;> omega
    refine Module.End.mapsTo_aeval_of_eval_eq_zero (s := s) (e := fun i ↦ e i n)
      (T := LinearMap.id)
      (H := ⨅ i, relaxed P s (n + 1) i) (fun i _ ↦ hl i) ?_ ?_ ?_ ?_ ?_ hx
    · intro i hi
      simpa [relaxed, hi] using hd i hi
    · intro i hi
      simpa [relaxed, hi, sub_eq_add_neg, add_comm] using hc i hi n
    · intro i _ y hy
      exact (Submodule.mem_iInf _).mp hy i
    · intro i hi y hy
      simpa [relaxed, hi] using (Submodule.mem_iInf _).mp hy i
    · exact fun i hi ↦ dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ hi)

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
  refine clear_relaxed (s := Finset.univ.filter fun i ↦ a i = -1)
    (e := fun i k ↦ (↑(q ^ (-(k : ℤ))) : R) * ξ i)
    ha (fun i _ ↦ (Submodule.mem_endPreserving R).mpr fun _ hy ↦
      D.le_comap_of_scalar (ha i (by decide : (0 : ℤ) ≤ 0 + 1)) _ (hc i 0) hy)
    ?_ n (iterate_mem_relaxed ?_ ?_ hx n)
  · intro i hi k y hy
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [hi'] using hc i (-(k : ℤ) - 1) y hy
  · intro i hi k y hy
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [hi', sub_eq_add_neg] using (hf i k y).mpr hy
  · intro i hi y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ha i (by have := hs i; omega : 0 ≤ 0 + a i) ((hf i 0 y).mpr hy)

/-- For inverse iterates positive labels contribute, starting at q ξ
and continuing through q^n ξ. -/
theorem clear_backward (n : ℕ) {x : M} (hx : x ∈ ⨅ i, P i 0) :
    aeval D (∏ k ∈ Finset.range n, ∏ i with a i = 1,
      (X - C ((↑(q ^ (k + 1)) : R) * ξ i))) ((F.symm.toLinearMap ^ n) x) ∈ ⨅ i, P i 0 := by
  have hb (i : ι) (k : ℤ) (y : M) (hy : y ∈ P i k) : F.symm y ∈ P i (k - a i) := by
    rw [← hf, F.apply_symm_apply, sub_add_cancel]
    exact hy
  refine clear_relaxed (s := Finset.univ.filter fun i ↦ a i = 1)
    (e := fun i k ↦ (↑(q ^ (k + 1)) : R) * ξ i)
    ha (fun i _ ↦ (Submodule.mem_endPreserving R).mpr fun _ hy ↦
      D.le_comap_of_scalar (ha i (by decide : (0 : ℤ) ≤ 0 + 1)) _ (hc i 0) hy)
    ?_ n (iterate_mem_relaxed ?_ ?_ hx n)
  · intro i hi k y hy
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [hi', sub_eq_add_neg, add_comm, ← zpow_natCast] using hc i (-(k : ℤ) - 1) y hy
  · intro i hi k y hy
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [hi'] using hb i k y hy
  · intro i hi y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ha i (by have := hs i; omega : 0 ≤ 0 - a i) (hb i 0 y hy)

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
