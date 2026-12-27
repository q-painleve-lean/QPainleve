/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Quotient.Basic
import QPainleve.LinearAlgebra.Matrix.CycleEnergy

/-!
# Shortest representatives modulo a null cycle

Use the negative of the pairing for the squared norm. The difference of
two classes meeting the cycle once maximizes its self-pairing modulo the
boundary. This statement does not require independence of the cycle vectors.
-/

public section

open TauCeti Matrix Submodule

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}
  {n : ℕ} [NeZero n] {D : ZMod n → M} (h : B.HasCyclePairings D)
  (hd : ∀ i, B (D i) (∑ j, D j) = 0)

include h hd in
/-- The pairing on integral combinations of boundary components is the
negative of the energy pairing. -/
theorem HasCyclePairings.pairing_sum_sum (a b : ZMod n → ℤ) :
    B (∑ i, a i • D i) (∑ j, b j • D j) = -(a ⬝ᵥ (cyclicLaplacian n ℤ *ᵥ b)) := by
  have he := h.gram_eq_neg_cyclicLaplacian_iff.mpr hd
  rw [← dotProduct_neg, ← neg_mulVec, ← he]
  simp only [dotProduct, mulVec, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

include h hd in
/-- Within the boundary span the only isotropic classes are integral
multiples of the total boundary. -/
theorem HasCyclePairings.exists_smul_of_self_eq_zero {z : M}
    (hz : z ∈ span ℤ (Set.range D)) (hz' : B z z = 0) :
    ∃ c : ℤ, z = c • ∑ i, D i := by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
  rw [h.pairing_sum_sum hd, neg_eq_zero] at hz'
  have he (i j : ZMod n) : a i ≤ a j := by
    have := two_mul_sub_le_dotProduct_cyclicLaplacian a i j
    omega
  refine ⟨a 0, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [le_antisymm (he i 0) (he 0 i)]

include h hd in
/-- An effective boundary contribution to a degree-one class of square
minus one vanishes under the two nonnegative intersection inequalities. -/
theorem HasCyclePairings.eq_zero_of_add_self_eq_neg_one {e z : M} (hs : B.IsSymm)
    (hz : z ∈ span ℤ (Set.range D)) (he : B e (∑ i, D i) = 1)
    (he' : -1 ≤ B e e) (hez : 0 ≤ B e z) (hz' : 0 ≤ B (e + z) z)
    (hsq : B (e + z) (e + z) = -1) : z = 0 := by
  simp only [map_add, LinearMap.add_apply, hs.eq z e] at hz' hsq
  have hez' : B e z = 0 := by omega
  obtain ⟨c, rfl⟩ := h.exists_smul_of_self_eq_zero hd hz (by omega)
  simp [he] at hez'
  simp [hez']

variable (hs : B.IsSymm) {x y : M} {i j : ZMod n}

include h hd hs in
/-- A class pairing with the components by a difference of two evaluations
is shortest in its coset for the negative intersection pairing. -/
theorem HasCyclePairings.self_le_of_sub_mem_span
    (hx : ∀ k, B x (D k) = (if k = i then 1 else 0) - (if k = j then 1 else 0))
    (hy : y - x ∈ span ℤ (Set.range D)) : B y y ≤ B x x := by
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℤ).mp hy
  let z := ∑ k, a k • D k
  have hz : B x z = a i - a j := by
    simp [z, hx, mul_sub, Finset.sum_sub_distrib]
  have hzz : B z z = -(a ⬝ᵥ (cyclicLaplacian n ℤ *ᵥ a)) := h.pairing_sum_sum hd a a
  rw [show y = x + z from (sub_eq_iff_eq_add'.mp ha.symm), map_add B, LinearMap.add_apply,
    map_add, map_add, hs.eq z x, hz, hzz]
  have := two_mul_sub_le_dotProduct_cyclicLaplacian a i j
  omega

variable {E O : M} (hE : ∀ k, B E (D k) = if k = i then 1 else 0)
  (hO : ∀ k, B O (D k) = if k = j then 1 else 0)

include h hd hs hE hO

/-- Two classes meeting the boundary once and having square minus one
have difference of maximal self-pairing in its boundary coset. -/
theorem HasCyclePairings.isLeast_neg_self_sub (he : B E E = -1) (ho : B O O = -1) :
    IsLeast {q : ℤ | ∃ y : M, (Submodule.Quotient.mk y : M ⧸ span ℤ (Set.range D)) =
      Submodule.Quotient.mk (E - O) ∧ -B y y = q} (2 + 2 * B E O) := by
  have heq : -B (E - O) (E - O) = 2 + 2 * B E O := by
    simp only [map_sub, LinearMap.sub_apply, he, ho, hs.eq O E]
    omega
  refine ⟨⟨E - O, rfl, heq⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← heq, neg_le_neg_iff]
  apply h.self_le_of_sub_mem_span hd hs (i := i) (j := j) _ ((Submodule.Quotient.eq _).mp hy)
  intro k
  rw [map_sub, LinearMap.sub_apply, hE, hO]

variable (he : B E E = -1) (ho : B O O = -1) (hne : 0 ≤ B E O)

include he ho hne

/-- Two distinct exceptional classes of nonnegative mutual intersection
remain distinct modulo the boundary. -/
theorem HasCyclePairings.mk_ne_of_nonneg :
    (Submodule.Quotient.mk E : M ⧸ span ℤ (Set.range D)) ≠ Submodule.Quotient.mk O := by
  intro heq
  have hzero : (Submodule.Quotient.mk (E - O) : M ⧸ span ℤ (Set.range D)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.eq _).mp heq)
  have : 2 + 2 * B E O ≤ 0 := (h.isLeast_neg_self_sub hd hs hE hO he ho).2
    ⟨0, by simp [hzero], by simp⟩
  omega

/-- A difference coset contains a root exactly for disjoint exceptional classes. -/
theorem HasCyclePairings.exists_self_eq_neg_two_iff :
    (∃ y : M, (Submodule.Quotient.mk y : M ⧸ span ℤ (Set.range D)) =
      Submodule.Quotient.mk (E - O) ∧ B y y = -2) ↔ B E O = 0 := by
  have hl := h.isLeast_neg_self_sub hd hs hE hO he ho
  constructor
  · rintro ⟨y, hy, hy'⟩
    have := hl.2 ⟨y, hy, rfl⟩
    omega
  · intro hzero
    obtain ⟨y, hy, hy'⟩ := hl.1
    exact ⟨y, hy, by omega⟩

end LinearMap.BilinForm
