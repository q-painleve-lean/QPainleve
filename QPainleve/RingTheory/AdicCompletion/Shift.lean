/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.Coefficients
public import Mathlib.LinearAlgebra.Pi

/-!
# Principal adic completion from shifted blocks of coefficients

Multiplying by the parameter shifts the coefficients at each label by its
positive width. It suffices to determine the image and kernel at precision one.
-/

public noncomputable section

open Submodule

namespace AdicCompletion

variable {R S M ι : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module S M] [Module R M]
  {V : ι → ℕ → Type*} [∀ i n, AddCommGroup (V i n)] [∀ i n, Module R (V i n)]
  {c : ∀ i n, M →ₗ[R] V i n} {b : ι → ℕ} {z : S}

variable (hk : ∀ x, (∃ y, z • y = x) ↔ ∀ i, ∀ s < b i, c i s x = 0)
  (e : ∀ i s, V i s ≃ₗ[R] V i (s + b i))
  (he : ∀ i s x, c i (s + b i) (z • x) = e i s (c i s x))
  (hs : ∀ v : ∀ i s, V i s, ∃ x, ∀ i, ∀ s < b i, c i s x = v i s)

include hk in
/-- The order-`n` kernel is exactly the image of multiplication by `z^n`. -/
theorem mem_pow_smul_top_iff_coefficients
    (hz : ∀ i s x, c i (s + b i) (z • x) = 0 ↔ c i s x = 0) (n : ℕ) (x : M) :
    x ∈ (Ideal.span {z} ^ n • ⊤ : Submodule S M) ↔
      ∀ i, ∀ s < n * b i, c i s x = 0 := by
  simp only [Ideal.span_singleton_pow, ideal_span_singleton_smul,
    mem_smul_pointwise_iff_exists, mem_top, true_and]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_smul, Nat.succ_mul]
    constructor
    · rintro ⟨y, rfl⟩ i s h
      by_cases hsb : s < b i
      · exact (hk _).mp ⟨_, rfl⟩ i s hsb
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hsb)
      exact (hz i t _).mpr ((ih _).mp ⟨y, rfl⟩ i t (by omega))
    · intro hx
      obtain ⟨y, rfl⟩ := (hk x).mpr fun i s h ↦ hx i s (by omega)
      have hy : ∀ i, ∀ s < n * b i, c i s y = 0 := by
        intro i s h
        apply (hz i s _).mp
        exact hx i _ (by omega)
      obtain ⟨w, hw⟩ := (ih y).mpr hy
      exact ⟨w, by rw [hw]⟩

include he hs in
/-- Solve interpolation to arbitrary precision by lifting the first block,
subtracting it, and shifting the remaining data back one block. -/
theorem exists_truncated_coefficients
    (hz : ∀ y i, ∀ s < b i, c i s (z • y) = 0) (n : ℕ) (v : ∀ i s, V i s) :
    ∃ x, ∀ i, ∀ s < n * b i, c i s x = v i s := by
  induction n generalizing v with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := hs v
    obtain ⟨y, hy⟩ := ih fun i s ↦ (e i s).symm (v i (s + b i) - c i (s + b i) x)
    refine ⟨z • y + x, fun i s h ↦ ?_⟩
    rw [map_add]
    by_cases hsb : s < b i
    · rw [hz y i s hsb, zero_add, hx i s hsb]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hsb)
    rw [Nat.succ_mul] at h
    rw [he, hy i t (by omega), LinearEquiv.apply_symm_apply, sub_add_cancel]

variable [Algebra R S] [IsScalarTower R S M]
  (hb : ∀ i, 0 < b i)

/-- The completion in the chart parameter has one factor for every nonnegative
degree of each label. No freeness or finiteness of the factors is needed. -/
def shiftedCoefficientsEquiv (hb : ∀ i, 0 < b i)
    (hk : ∀ x, (∃ y, z • y = x) ↔ ∀ i, ∀ s < b i, c i s x = 0)
    (e : ∀ i s, V i s ≃ₗ[R] V i (s + b i))
    (he : ∀ i s x, c i (s + b i) (z • x) = e i s (c i s x))
    (hs : ∀ v : ∀ i s, V i s, ∃ x, ∀ i, ∀ s < b i, c i s x = v i s) :
    AdicCompletion (Ideal.span {z}) M ≃ₗ[R] ∀ i s, V i s := by
  let J (n : ℕ) : Set (Σ _ : ι, ℕ) := {p | p.2 < n * b p.1}
  have hm : Monotone J := fun _ _ h _ hp ↦ lt_of_lt_of_le hp (Nat.mul_le_mul_right _ h)
  have hex (p : Σ _ : ι, ℕ) : ∃ n, p ∈ J n :=
    ⟨p.2 + 1, lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (hb p.1))⟩
  refine (coefficientsEquiv (I := Ideal.span {z}) (c := fun p ↦ c p.1 p.2)
    hex ?_ hm ?_).trans (LinearEquiv.piCurry R V)
  · intro n x
    rw [mem_pow_smul_top_iff_coefficients hk (by
      intro i s x
      rw [he, map_eq_zero_iff _ (e i s).injective])]
    exact ⟨fun h p hp ↦ h p.1 p.2 hp, fun h i s hsi ↦ h ⟨i, s⟩ hsi⟩
  · intro n v
    obtain ⟨x, hx⟩ := exists_truncated_coefficients e he hs
      (fun y ↦ (hk _).mp ⟨y, rfl⟩) n (Sigma.curry v)
    exact ⟨x, fun p hp ↦ hx p.1 p.2 hp⟩

@[simp] theorem shiftedCoefficientsEquiv_of (x : M) (i : ι) (s : ℕ) :
    shiftedCoefficientsEquiv hb hk e he hs (of _ _ x) i s = c i s x := by
  simp only [shiftedCoefficientsEquiv, LinearEquiv.trans_apply, LinearEquiv.piCurry_apply,
    Sigma.curry]
  erw [coefficientsEquiv_apply, coefficients_of]

end AdicCompletion
