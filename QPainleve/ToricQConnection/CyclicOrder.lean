/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Determinant
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Local determinant estimates for cyclic sections

A Laurent matrix whose entry orders are bounded below by the sum of a row
and a column weight has its determinant in the lattice of the rounded total.
For mixed finite lattices this counts either forced zeros or possible poles,
depending on the sign of the elementary modification.
-/

public section

open scoped LaurentSeries
open Finset

open TauCeti.LaurentSeries

namespace QPainleve.ToricQConnection

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Local determinant estimate for two lattices in adapted coordinates. `S` indexes
the modified rows, `T` the columns kept in the old lattice. In rank three with
one modified row, a pole can occur for both cuts `#T = 1` and `#T = 2`. -/
theorem det_mem_lattice_of_modification (A : Matrix ι ι R⸨X⸩) (S T : Finset ι)
    {a : ℤ} (ha : a = 1 ∨ a = -1)
    (h : ∀ i j, A i j ∈ lattice R R (if i ∈ S ∧ j ∉ T then a else 0)) :
    A.det ∈ lattice R R (if 0 < a then ((S.card - T.card : ℕ) : ℤ)
      else -((min S.card (Fintype.card ι - T.card) : ℕ) : ℤ)) := by
  let u (i : ι) := if i ∈ S then (1 : ℚ) else 0
  let v (i : ι) := if i ∈ T then (1 : ℚ) else 0
  have hu : ∑ i, u i = (S.card : ℚ) := by simp [u]
  have hv : ∑ i, v i = (T.card : ℚ) := by simp [v]
  rcases ha with rfl | rfl
  · rw [ite_eq_left zero_lt_one]
    rcases le_total S.card T.card with ht | ht
    · rw [Nat.sub_eq_zero_of_le ht, Nat.cast_zero]
      simpa using det_mem_lattice_of_weights A (fun _ ↦ 0) (fun _ ↦ 0) (fun i j ↦
        lattice_antitone (by split <;> norm_num) (h i j))
    · have hp := det_mem_lattice_of_weights A u (fun j ↦ -v j) (fun i j ↦ by
        apply lattice_antitone _ (h i j)
        simp only [u, v]
        split_ifs <;> norm_num
        tauto)
      rw [hu, sum_neg_distrib, hv, ← sub_eq_add_neg, ← Nat.cast_sub ht] at hp
      simpa using hp
  · rw [ite_eq_right (not_lt.mpr (show (-1 : ℤ) ≤ 0 by decide))]
    rcases le_total S.card (Fintype.card ι - T.card) with ht | ht
    · rw [min_eq_left ht]
      have hp := det_mem_lattice_of_weights A (fun i ↦ -u i) (fun _ ↦ 0) (fun i j ↦ by
        apply lattice_antitone _ (h i j)
        simp only [u]
        split_ifs <;> norm_num
        tauto)
      rw [sum_neg_distrib, hu, sum_const_zero, add_zero, ← Int.cast_natCast, ← Int.cast_neg,
        Int.ceil_intCast] at hp
      exact hp
    · rw [min_eq_right ht]
      have hp := det_mem_lattice_of_weights A (fun _ ↦ 0) (fun j ↦ v j - 1) (fun i j ↦ by
        apply lattice_antitone _ (h i j)
        simp only [v]
        split_ifs <;> norm_num
        tauto)
      rw [sum_sub_distrib, hv] at hp
      have htc := T.card_le_univ
      rw [sum_const_zero, zero_add, sum_const, card_univ, nsmul_eq_mul, mul_one, ← neg_sub,
        ← Nat.cast_sub htc, ← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast] at hp
      exact hp

/-- The constant part of the row weights in a ramified rank-`m` block with
`w` copies. Set `H = 0` at zero and `H = m` for the twist by minus infinity. -/
theorem sum_cyclicRowOffset (m w : ℕ) [NeZero m] (H : ℚ) :
    (∑ p : Fin m × Fin w, (H + p.2.val - p.1.val) / m) =
      (w : ℚ) * H + w * (w - (m : ℚ)) / 2 := by
  have hs (n : ℕ) : (∑ i : Fin n, (i.val : ℚ)) * 2 = n * (n - 1 : ℚ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℚ))]
    exact Finset.sum_range_natCast_mul_two n
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  have hw := hs w
  have hm := hs m
  have hm' : (0 : ℚ) < m := by exact_mod_cast NeZero.pos m
  field_simp
  nlinarith [congrArg (fun x : ℚ ↦ w * x) hm, congrArg (fun x : ℚ ↦ m * x) hw]

/-- At one ramified end, the entry bounds imply the lower bound for the
determinant in the adapted frame. The rows are grouped by arbitrary cyclic
blocks with possibly different ranks, multiplicities, twists and slopes.
The column estimate `hs` applies to every assignment of columns to blocks. -/
theorem det_mem_lattice_of_cyclicRows {B : Type*} [Fintype B] (m w : B → ℕ)
    [∀ b, NeZero (m b)] (e : ι ≃ Σ b, Fin (m b) × Fin (w b))
    (A : Matrix ι ι R⸨X⸩) (H : B → ℚ) (s : B → ι → ℚ) {L : ℚ}
    (h : ∀ i j, A i j ∈ lattice R R
      ⌈(H (e i).1 + (e i).2.2.val - (e i).2.1.val) / m (e i).1 + s (e i).1 j⌉)
    (hs : ∀ σ : Equiv.Perm ι, L ≤ ∑ j, s (e (σ j)).1 j) :
    A.det ∈ lattice R R
      ⌈(∑ b, ((w b : ℚ) * H b + w b * (w b - (m b : ℚ)) / 2)) + L⌉ := by
  let u (p : Σ b, Fin (m b) × Fin (w b)) :=
    (H p.1 + p.2.2.val - p.2.1.val) / m p.1
  apply det_mem_lattice_of_permutation_bound A (fun i j ↦ u (e i) + s (e i).1 j) h
  intro σ
  have hu : ∑ j, u (e (σ j)) = ∑ p, u p := Equiv.sum_comp (σ.trans e) u
  conv_rhs => rw [sum_add_distrib, hu, Fintype.sum_sigma]
  simp only [u, sum_cyclicRowOffset]
  exact add_le_add_right (hs σ) _

end QPainleve.ToricQConnection
