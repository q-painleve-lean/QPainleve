/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import QPainleve.Data.ZMod.Cyclic.Difference
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import QPainleve.LinearAlgebra.Matrix.CycleEnergy
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Shortest representatives modulo a null cycle

Use the negative of the pairing for the squared norm. The difference of
two classes meeting the cycle once maximizes its self-pairing modulo the
boundary. This statement does not require independence of the cycle vectors.
-/

public section

open TauCeti Matrix Submodule

namespace LinearMap.BilinForm

section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {M : Type*} [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  {n : ℕ} [NeZero n] {D : ZMod n → M} (h : B.HasCyclePairings D)
  (hd : ∀ i, B (D i) (∑ j, D j) = 0)

include h hd in
/-- Within the boundary span the only isotropic classes are scalar
multiples of the total boundary. -/
theorem HasCyclePairings.exists_smul_of_self_eq_zero {z : M}
    (hz : z ∈ span R (Set.range D)) (hz' : B z z = 0) :
    ∃ c : R, z = c • ∑ i, D i := by
  obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun R).mp hz
  rw [h.pairing_sum_sum hd, neg_eq_zero] at hz'
  rw [dotProduct_cyclicLaplacian_mulVec] at hz'
  have he (i : ZMod n) : a i = a (i + 1) :=
    sub_eq_zero.mp ((Finset.sum_mul_self_eq_zero_iff Finset.univ
      (fun j ↦ a j - a (j + 1))).mp hz' i (Finset.mem_univ _))
  have hc := ZMod.eq_zero_index_of_add_one a (fun i ↦ (he i).symm)
  exact ⟨a 0, by simp only [hc, Finset.smul_sum]⟩

include h hd in
/-- A boundary contribution vanishes if it meets both classes nonnegatively,
does not increase the square and the original class has nonzero degree. -/
theorem HasCyclePairings.eq_zero_of_self_add_le {e z : M} (hs : B.IsSymm)
    (hz : z ∈ span R (Set.range D)) (he : B e (∑ i, D i) ≠ 0)
    (hez : 0 ≤ B e z) (hz' : 0 ≤ B (e + z) z)
    (hsq : B (e + z) (e + z) ≤ B e e) : z = 0 := by
  rw [map_add, LinearMap.add_apply] at hz'
  rw [hs.apply_add_self] at hsq
  have hez' : B e z = 0 := by linarith
  obtain ⟨c, rfl⟩ := h.exists_smul_of_self_eq_zero hd hz (by linarith)
  rw [map_smul, smul_eq_mul] at hez'
  rw [(mul_eq_zero.mp hez').resolve_right he, zero_smul]

end

variable {M : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}
  {n : ℕ} [NeZero n] {D : ZMod n → M} (h : B.HasCyclePairings D)
  (hd : ∀ i, B (D i) (∑ j, D j) = 0)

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
  rw [show y = x + z from (sub_eq_iff_eq_add'.mp ha.symm), hs.apply_add_self, hz, hzz]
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
    rw [sub_eq_add_neg, hs.apply_add_self]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, he, ho]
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
