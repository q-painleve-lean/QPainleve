/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.NegOneProjection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Disjointness of simultaneous contractions

A positive null weighting and even off-diagonal row sums exclude a neighboring
pair of vectors of square −1. Indeed, each would need strictly larger weight
than the other. The parity condition counts a digon's two intersections and
survives contraction, even though a contracted class becomes zero.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] {B : BilinForm ℤ M}
  {D : ι → M} {w : ι → ℤ}

/-- A family with nonnegative off-diagonal entries and even off-diagonal row sums,
together with a positive integral null weighting of its Gram matrix. We allow
zero vectors to retain contracted labels. -/
@[mk_iff]
structure HasPositiveNullWeights (B : BilinForm ℤ M) (D : ι → M) (w : ι → ℤ) : Prop where
  /-- All multiplicities are strictly positive. -/
  pos : ∀ i, 0 < w i
  /-- Different vertices have nonnegative intersection. -/
  nonneg : ∀ i j, i ≠ j → 0 ≤ B (D i) (D j)
  /-- The total incidence at each vertex is even. -/
  even : ∀ i, Even ((∑ j, B (D i) (D j)) - B (D i) (D i))
  /-- The weighted sum pairs to zero with every member of the family. -/
  null : ∀ i, ∑ j, w j * B (D i) (D j) = 0

namespace HasPositiveNullWeights

variable (h : B.HasPositiveNullWeights D w)

include h in
/-- Each neighbor of a vertex of square −1 has strictly smaller weight.
In particular no label of weight one can be contracted. -/
theorem weight_lt_of_pairing_ne_zero {i j : ι} (hi : B (D i) (D i) = -1)
    (hne : i ≠ j) (hij : B (D i) (D j) ≠ 0) : w j < w i := by
  classical
  let S := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have ha := h.even i
  have hn := h.null i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
    add_sub_cancel_left] at ha
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj,
    hi, mul_neg_one] at hn
  have hb : 1 ≤ B (D i) (D j) := by
    have := h.nonneg i j hne
    omega
  have hp := h.pos j
  have hl : w j + (B (D i) (D j) - 1) ≤ w j * B (D i) (D j) := by
    nlinarith
  have hs : 0 ≤ ∑ k ∈ S, B (D i) (D k) := Finset.sum_nonneg fun k hk ↦
    h.nonneg i k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
  have ht : ∑ k ∈ S, B (D i) (D k) ≤ ∑ k ∈ S, w k * B (D i) (D k) := by
    refine Finset.sum_le_sum fun k hk ↦ le_mul_of_one_le_left ?_ (h.pos k)
    exact h.nonneg i k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
  obtain ⟨a, ha⟩ := ha
  dsimp only [S] at hs ht
  omega

include h in
/-- A vertex of square −1 has strictly larger weight than some other vertex. -/
theorem exists_weight_lt_of_square_neg_one {i : ι} (hi : B (D i) (D i) = -1) :
    ∃ j, w j < w i := by
  by_contra! hmin
  have hz := h.null i
  rw [Finset.sum_eq_single i, hi, mul_neg_one, neg_eq_zero] at hz
  · exact (h.pos i).ne' hz
  · intro j _ hj
    have hij := not_not.mp (mt (h.weight_lt_of_pairing_ne_zero hi (Ne.symm hj)) (hmin j).not_gt)
    rw [hij, mul_zero]
  · simp

include h in
/-- When orthogonality is reflexive, two different candidates for
contraction are orthogonal. -/
theorem pairing_eq_zero_of_square_neg_one (hB : B.IsRefl) {i j : ι}
    (hi : B (D i) (D i) = -1) (hj : B (D j) (D j) = -1) (hne : i ≠ j) :
    B (D i) (D j) = 0 := by
  by_contra hij
  have hji := mt hB.eq_iff.mpr hij
  exact (h.weight_lt_of_pairing_ne_zero hi hne hij).not_gt
    (h.weight_lt_of_pairing_ne_zero hj hne.symm hji)

include h in
/-- Updating the entire family keeps the same positive null weighting and
even incidences. The vector at the contracted index becomes zero. -/
theorem projectOffNegOne (hB : B.IsSymm) {k : ι} (hk : B (D k) (D k) = -1) :
    B.HasPositiveNullWeights (B.projectOffNegOne (D k) ∘ D) w := by
  have update (i j) : B (B.projectOffNegOne (D k) (D i)) (B.projectOffNegOne (D k) (D j)) =
      B (D i) (D j) + B (D i) (D k) * B (D k) (D j) := by
    exact B.projectOffNegOne_pairing _ _ hk
  refine ⟨h.pos, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.comp_apply, Function.comp_apply, update]
    by_cases hi : i = k
    · simp [hi, hk]
    by_cases hj : j = k
    · simp [hj, hk]
    exact add_nonneg (h.nonneg i j hij) (mul_nonneg (h.nonneg i k hi) (h.nonneg k j (Ne.symm hj)))
  · intro i
    simp only [Function.comp_apply, update,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have he := (h.even k).mul_left (B (D i) (D k))
    rw [hk] at he
    have hp := Int.even_mul_succ_self (B (D i) (D k))
    rw [hB.eq (D k) (D i)]
    convert ((h.even i).add he).sub hp using 1
    ring
  · intro i
    simp only [Function.comp_apply, update, mul_add,
      Finset.sum_add_distrib, h.null, zero_add]
    simp_rw [mul_left_comm _ (B (D i) (D k)), ← Finset.mul_sum, h.null, mul_zero]

end HasPositiveNullWeights

end LinearMap.BilinForm
