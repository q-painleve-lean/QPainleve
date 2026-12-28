/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Jump
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Leading degrees of translates in a filtered module

A shift of nonzero degree gives pairwise different leading degrees along
a Laurent orbit. A combination whose earliest coefficient is a unit
retains that earliest degree over an arbitrary coefficient ring.
-/

public section

open TauCeti

namespace TauCeti.HasFiltrationJump

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {d : ι → ℤ} {s : Finset ι} {i : ι}
  (hF : Antitone F)

/-- A unique lowest summand determines the jump of the sum. The higher
terms only have to belong to the next step. -/
theorem sum_of_unique_min {v : ι → M} (hF : Antitone F) (hi : i ∈ s)
    {k : ℤ} (hv : HasFiltrationJump F (v i) k)
    (ht : ∀ j ∈ s, j ≠ i → v j ∈ F (k + 1)) :
    HasFiltrationJump F (∑ j ∈ s, v j) k := by
  classical
  rw [← Finset.add_sum_erase _ v hi]
  exact add_of_lt hF hv ((F (k + 1)).sum_mem fun j hj ↦
    ht j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1) (by omega)

include hF

/-- Distinct degrees give linear independence if no nonzero coefficient
kills the corresponding leading class. -/
theorem linearIndependent_of_injective {v : ι → M} (hd : Function.Injective d)
    (hv : ∀ i, ∀ a : R, a ≠ 0 → HasFiltrationJump F (a • v i) (d i)) :
    LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (s.filter fun l ↦ g l ≠ 0) d
    ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
  obtain ⟨hjs, hgj⟩ := Finset.mem_filter.mp hj
  apply (sum_of_unique_min (v := fun l ↦ g l • v l) hF hjs (hv j _ hgj) ?_).ne_zero he
  intro l hl hlj
  by_cases hg : g l = 0
  · simp [hg]
  have hlt := lt_of_le_of_ne (hjmin l (Finset.mem_filter.mpr ⟨hl, hg⟩)) (hd.ne hlj.symm)
  exact hF (Int.add_one_le_of_lt hlt) (hv l _ hg).mem

end TauCeti.HasFiltrationJump

namespace LinearEquiv

section Powers

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ℤ → Submodule R M} {b : ℤ} {T : M ≃ₗ[R] M}
  (ht : ∀ n x, T x ∈ F (n + b) ↔ x ∈ F n)

include ht

/-- An equivalence transporting membership exactly by a fixed step
maps each step back by the opposite shift. -/
theorem map_symm_of_mem_step_iff (n : ℤ) :
    (F n).map T.symm.toLinearMap = F (n + -b) := by
  rw [← Submodule.comap_equiv_eq_map_symm]
  ext x
  simpa only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, neg_add_cancel_right] using
    ht (n + -b) x

/-- All integral powers move the filtration by the corresponding multiple. -/
theorem zpow_mem_step_iff (n m : ℤ) (x : M) :
    (T ^ m) x ∈ F (n + m * b) ↔ x ∈ F n := by
  induction m using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih =>
    rw [add_mul, one_mul, ← add_assoc, add_comm k, zpow_add, zpow_one,
      mul_apply_eq_comp, ht, ih]
  | pred k _ ih =>
    rw [← ht, sub_mul, one_mul, add_assoc, sub_add_cancel,
      ← mul_apply_eq_comp, ← zpow_one_add, add_sub_cancel, ih]

/-- The order at an endpoint is affine in the exponent of the translation. -/
theorem hasFiltrationJump_zpow_iff (n m : ℤ) (x : M) :
    HasFiltrationJump F ((T ^ m) x) (n + m * b) ↔ HasFiltrationJump F x n := by
  rw [hasFiltrationJump_iff, hasFiltrationJump_iff, add_right_comm n, zpow_mem_step_iff ht,
    zpow_mem_step_iff ht]

end Powers

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {b : ℤ} {T : M ≃ₗ[R] M}
  (ht : ∀ n x, T x ∈ F (n + b) ↔ x ∈ F n)

include ht

/-- A family with distinct leading degrees modulo the shift yields a
linearly independent family of Laurent translates. -/
theorem linearIndependent_zpow_orbits {ι : Type*} (hF : Antitone F)
    {d : ι → ℤ} {v : ι → M}
    (hd : Function.Injective fun p : ι × ℤ ↦ d p.1 + p.2 * b)
    (hv : ∀ i, ∀ a : R, a ≠ 0 → HasFiltrationJump F (a • v i) (d i)) :
    LinearIndependent R (fun p : ι × ℤ ↦ (T ^ p.2) (v p.1)) := by
  refine HasFiltrationJump.linearIndependent_of_injective hF hd ?_
  rintro ⟨i, m⟩ a ha
  rw [← map_smul]
  exact (hasFiltrationJump_zpow_iff ht _ _ _).mpr (hv i a ha)

/-- For a Laurent combination a unit at the minimum shifted degree suffices.
Other coefficients need not be regular. -/
theorem hasFiltrationJump_sum_zpow (hF : Antitone F) {n : ℤ} {x : M}
    (hx : HasFiltrationJump F x n) {s : Finset ℤ} {m : ℤ} (hm : m ∈ s)
    (hl : ∀ i ∈ s, i ≠ m → m * b < i * b) {c : ℤ → R} (hc : IsUnit (c m)) :
    HasFiltrationJump F (∑ i ∈ s, c i • (T ^ i) x) (n + m * b) := by
  apply HasFiltrationJump.sum_of_unique_min hF hm
  · exact (hasFiltrationJump_smul_iff' hc.unit).mpr
      ((hasFiltrationJump_zpow_iff ht n m x).mpr hx)
  · intro i hi hne
    have hu := (hasFiltrationJump_zpow_iff ht n i x).mpr hx
    have := hl i hi hne
    exact (F _).smul_mem _ (hF (by omega : n + m * b + 1 ≤ n + i * b) hu.mem)

variable (hF : Antitone F) (hex : ⨆ n, F n = ⊤) (hsep : ⨅ n, F n = ⊥)

include hF hex hsep

/-- Injectivity of a Laurent combination with a unit at the extreme exponent
selected by the sign of the shift. -/
theorem injective_sum_zpow {s : Finset ℤ} {m : ℤ} (hm : m ∈ s)
    (hl : ∀ i ∈ s, i ≠ m → m * b < i * b) {c : ℤ → R} (hc : IsUnit (c m)) :
    Function.Injective (fun x ↦ ∑ i ∈ s, c i • (T ^ i) x) := by
  intro x y he
  by_contra hne
  obtain ⟨n, hn⟩ := exists_hasFiltrationJump hF hex hsep (sub_ne_zero.mpr hne)
  apply (hasFiltrationJump_sum_zpow ht hF hn hm hl hc).ne_zero
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib, he, sub_self]

end LinearEquiv

/-- For an eigenvector with unit eigenvalue one bound already implies every
bound when the shift is nonzero. A positive shift only needs forward
transport, and a negative shift only needs reflection of membership. -/
theorem Submodule.mem_of_one_sided_shift {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ℤ → Submodule R M} {b : ℤ} {T : M → M}
    (hpos : 0 < b → ∀ n x, x ∈ F n → T x ∈ F (n + b))
    (hneg : b < 0 → ∀ n x, T x ∈ F (n + b) → x ∈ F n)
    (hF : Antitone F) (hb : b ≠ 0) {x : M} {a : ℤ} (hx : x ∈ F a)
    (u : Rˣ) (heq : T x = (u : R) • x) (m : ℤ) : x ∈ F m := by
  by_contra hm
  obtain ⟨n, _, _, hn⟩ := exists_hasFiltrationJump_of_mem_of_notMem hF hx hm
  have hu := (hasFiltrationJump_smul_iff' u).mpr hn
  rcases lt_or_gt_of_ne hb with h | h
  · apply (hasFiltrationJump_iff.mp hn).2
    exact hneg h (n + 1) _ (by rw [heq]; exact hF (by omega : n + 1 + b ≤ n) hu.mem)
  · apply (hasFiltrationJump_iff.mp hu).2
    change (u : R) • x ∈ _
    rw [← heq]
    exact hF (by omega : n + 1 ≤ n + b) (hpos h n _ hn.mem)

namespace LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {b : ℤ} {T : M →ₗ[R] M}

/-- A nonzero shift has no unit eigenvalue. For positive shifts only forward
transport is needed, and for negative shifts only reflection of membership. -/
theorem injective_sub_smul_of_one_sided_shift
    (hpos : 0 < b → ∀ n x, x ∈ F n → T x ∈ F (n + b))
    (hneg : b < 0 → ∀ n x, T x ∈ F (n + b) → x ∈ F n)
    (hF : Antitone F) (hex : ⨆ n, F n = ⊤) (hsep : ⨅ n, F n = ⊥)
    (hb : b ≠ 0) (u : Rˣ) :
    Function.Injective (fun x ↦ T x - (u : R) • x) := by
  intro x y he
  have heq : T (x - y) = (u : R) • (x - y) := by
    rw [map_sub, smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hF.directed_le (x := x - y)).mp
    (by rw [hex]; exact Submodule.mem_top)
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := R), ← hsep, Submodule.mem_iInf]
  exact Submodule.mem_of_one_sided_shift (T := T) hpos hneg hF hb hn u heq

/-- At a nonvertical endpoint every difference from an invertible scalar
is injective, for either sign of the nonzero shift. -/
theorem injective_sub_smul_of_shift (ht : ∀ n x, T x ∈ F (n + b) ↔ x ∈ F n)
    (hF : Antitone F) (hex : ⨆ n, F n = ⊤) (hsep : ⨅ n, F n = ⊥)
    (hb : b ≠ 0) (u : Rˣ) :
    Function.Injective (fun x ↦ T x - (u : R) • x) :=
  injective_sub_smul_of_one_sided_shift (fun _ n x ↦ (ht n x).mpr)
    (fun _ n x ↦ (ht n x).mp) hF hex hsep hb u

end LinearMap

namespace LinearEquiv

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  {F : ℤ → Submodule K V} {b : ℤ} {T : V ≃ₗ[K] V}

/-- On a field fiber every nonzero vector has linearly independent Laurent
translates if the filtration is exhaustive and separated. -/
theorem linearIndependent_zpow_of_shift (hF : Antitone F) (hex : ⨆ n, F n = ⊤)
    (hsep : ⨅ n, F n = ⊥) (ht : ∀ n x, T x ∈ F (n + b) ↔ x ∈ F n)
    (hb : b ≠ 0) {x : V} (hx : x ≠ 0) :
    LinearIndependent K (fun m : ℤ ↦ (T ^ m) x) := by
  obtain ⟨n, hn⟩ := exists_hasFiltrationJump hF hex hsep hx
  have hd : Function.Injective fun m : ℤ ↦ n + m * b :=
    fun _ _ he ↦ mul_right_cancel₀ hb (add_left_cancel he)
  refine HasFiltrationJump.linearIndependent_of_injective hF hd fun m a ha ↦ ?_
  exact (hasFiltrationJump_smul_iff ha).mpr ((hasFiltrationJump_zpow_iff ht n m x).mpr hn)

end LinearEquiv
