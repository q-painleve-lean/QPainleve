/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.CyclicOrder
public import QPainleve.ToricQConnection.CyclicDegree
import Mathlib.Algebra.BigOperators.WithTop

/-!
# Determinant of a cyclic section along the orbit of a finite point

For a nonzero finite point with infinite shift orbit, let `ev k` expand sections
at the `k`-th translate in coordinates identified by the shift. The step `M k` from
`k+1` back to `k` is integral except possibly at zero. At `k = -l`,
transporting the columns to zero puts the first `l+1` columns in the old
lattice. The remaining columns cross the defect once. The estimate counts
zeros and poles with their respective signs.
-/

public section

open scoped LaurentSeries Matrix
open Finset TauCeti.LaurentSeries

namespace QPainleve.ToricQConnection

variable {R : Type*} [CommRing R] {r : ℕ}

private theorem det_mem_lattice_zero {A : Matrix (Fin r) (Fin r) R⸨X⸩}
    (h : ∀ i j, A i j ∈ lattice R R 0) : A.det ∈ lattice R R 0 := by
  simpa using det_mem_lattice_of_weights A (fun _ ↦ 0) (fun _ ↦ 0)
    (fun i j ↦ by simpa using h i j)

private theorem mulVec_mem_lattice {A : Matrix (Fin r) (Fin r) R⸨X⸩}
    {v : Fin r → R⸨X⸩} {i : Fin r} {a : ℤ}
    (hA : ∀ j, A i j ∈ lattice R R a) (hv : ∀ j, v j ∈ lattice R R 0) :
    (A *ᵥ v) i ∈ lattice R R a := by
  rw [Matrix.mulVec_apply, dotProduct]
  apply Submodule.sum_mem
  intro j _
  simpa using mul_mem_lattice (hA j) (hv j)

variable {V : Type*} {F : V → V} {ev : ℤ → V → Fin r → R⸨X⸩}
  {M : ℤ → Matrix (Fin r) (Fin r) R⸨X⸩} {s : V}

private theorem iterate_mem
    (hF : ∀ k x, ev k (F x) = M k *ᵥ ev (k + 1) x)
    (hM : ∀ k, k ≠ 0 → ∀ i j, M k i j ∈ lattice R R 0)
    (hs : ∀ k i, ev k s i ∈ lattice R R 0)
    (j : ℕ) (k : ℤ) (hk : 0 < k ∨ k + j ≤ 0) (i : Fin r) :
    ev k (F^[j] s) i ∈ lattice R R 0 := by
  induction j generalizing k i with
  | zero => exact hs k i
  | succ j ih =>
    rw [Function.iterate_succ_apply', hF]
    exact mulVec_mem_lattice (hM k (by omega) i) (ih (k + 1) (by omega))

-- The backward transport is integral. Keep an integral inverse to its determinant
-- so that we can descend a lattice bound without any domain assumption.
private theorem exists_transport
    (hM : ∀ k, k ≠ 0 → ∀ i j, M k i j ∈ lattice R R 0)
    (hF : ∀ k x, ev k (F x) = M k *ᵥ ev (k + 1) x)
    (hback : ∀ k, k < 0 → ∃ U : Matrix (Fin r) (Fin r) R⸨X⸩,
      (∀ i j, U i j ∈ lattice R R 0) ∧ U * M k = 1) (l : ℕ) :
    ∃ T : Matrix (Fin r) (Fin r) R⸨X⸩, ∃ b ∈ lattice R R 0, b * T.det = 1 ∧
      (∀ i j, T i j ∈ lattice R R 0) ∧
      ∀ x, T *ᵥ ev (-l) (F^[l] x) = ev 0 x := by
  induction l with
  | zero =>
    refine ⟨1, 1, ?_, by simp, fun i j ↦ ?_, by simp⟩
    · simpa using coe_powerSeries_mem_lattice_zero (1 : PowerSeries R)
    rw [Matrix.one_apply]
    split
    · simpa using coe_powerSeries_mem_lattice_zero (1 : PowerSeries R)
    · exact zero_mem _
  | succ l ih =>
    obtain ⟨T, b, hb, hi, ht, hT⟩ := ih
    obtain ⟨U, hu, hU⟩ := hback (-(l.succ : ℤ)) (by omega)
    refine ⟨T * U, (M (-(l.succ : ℤ))).det * b, ?_, ?_, fun i j ↦ ?_, fun x ↦ ?_⟩
    · simpa using mul_mem_lattice (det_mem_lattice_zero (hM (-(l.succ : ℤ)) (by omega))) hb
    · rw [Matrix.det_mul, mul_assoc, ← mul_assoc b, hi, one_mul, mul_comm, ← Matrix.det_mul,
        hU, Matrix.det_one]
    · rw [Matrix.mul_apply]
      exact Submodule.sum_mem _ fun k _ ↦ by simpa using mul_mem_lattice (ht i k) (hu k j)
    · rw [Function.iterate_succ_apply', hF, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ U,
        hU, Matrix.one_mulVec, show -(l.succ : ℤ) + 1 = -(l : ℤ) by omega, hT]

/-- At the cut `-l` the first `l + 1` columns avoid the defect, while every later
column crosses it exactly once. `M 0` is written in adapted coordinates and `S`
is the set of its modified rows. The order bound includes a zero determinant. -/
theorem det_iterate_mem_lattice_at_cut
    (hF : ∀ k x, ev k (F x) = M k *ᵥ ev (k + 1) x)
    (hM : ∀ k, k ≠ 0 → ∀ i j, M k i j ∈ lattice R R 0)
    (hback : ∀ k, k < 0 → ∃ U : Matrix (Fin r) (Fin r) R⸨X⸩,
      (∀ i j, U i j ∈ lattice R R 0) ∧ U * M k = 1)
    (S : Finset (Fin r)) {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hdef : ∀ i j, M 0 i j ∈ lattice R R (if i ∈ S then a else 0))
    (hs : ∀ k i, ev k s i ∈ lattice R R 0) (l : Fin r) :
    (Matrix.of fun i (j : Fin r) ↦ ev (-l.val) (F^[j.val] s) i).det ∈ lattice R R
      (if 0 < a then ((S.card - (l.val + 1) : ℕ) : ℤ)
        else -((min S.card (r - (l.val + 1)) : ℕ) : ℤ)) := by
  obtain ⟨T, b, hb, hi, ht, hT⟩ := exists_transport hM hF hback l.val
  let A := Matrix.of fun i (j : Fin r) ↦ ev (-l.val) (F^[j.val] s) i
  have he (i j : Fin r) : (T * A) i j ∈ lattice R R (if i ∈ S ∧ j ∉ Iic l then a else 0) := by
    change (T *ᵥ ev (-l.val) (F^[j.val] s)) i ∈ _
    simp only [mem_Iic]
    by_cases hj : j ≤ l
    · simp only [hj, not_true_eq_false, and_false, ite_false]
      exact mulVec_mem_lattice (ht i) (iterate_mem hF hM hs _ _ (by omega))
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, j.val = l.val + (n + 1) := ⟨j.val - (l.val + 1), by omega⟩
      rw [hn, Function.iterate_add_apply, hT, Function.iterate_succ_apply', hF]
      simp only [zero_add, hj, not_false_eq_true, and_true]
      exact mulVec_mem_lattice (hdef i) (iterate_mem hF hM hs n 1 (.inl (by decide)))
  have hc := det_mem_lattice_of_modification (T * A) S (Iic l) ha he
  rw [Matrix.det_mul, Fin.card_Iic, Fintype.card_fin] at hc
  simpa only [← mul_assoc, hi, one_mul, zero_add] using mul_mem_lattice hb hc

/-- Sum of the orders of the cyclic determinant over a finite set of
orbit positions containing the cuts `0, -1, …, 2-r`. Outside these cuts the columns
are integral. A zero determinant contributes `⊤` to the sum.
For rank three and one modified row the bound is `0` at a zero and `-2` at a pole. -/
theorem finiteOrbitContribution_le_sum_orderTop
    (hF : ∀ k x, ev k (F x) = M k *ᵥ ev (k + 1) x)
    (hM : ∀ k, k ≠ 0 → ∀ i j, M k i j ∈ lattice R R 0)
    (hback : ∀ k, k < 0 → ∃ U : Matrix (Fin r) (Fin r) R⸨X⸩,
      (∀ i j, U i j ∈ lattice R R 0) ∧ U * M k = 1)
    (S : Finset (Fin r)) {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hdef : ∀ i j, M 0 i j ∈ lattice R R (if i ∈ S then a else 0))
    (hs : ∀ k i, ev k s i ∈ lattice R R 0) (I : Finset ℤ)
    (hI : ∀ l : ℕ, l + 1 < r → -(l : ℤ) ∈ I) :
    (finiteOrbitContribution r S.card a : WithTop ℤ) ≤
      ∑ k ∈ I, (Matrix.of fun i (j : Fin r) ↦ ev k (F^[j.val] s) i).det.orderTop := by
  let cuts := (range (r - 1)).image fun l : ℕ ↦ -(l : ℤ)
  have hc : cuts ⊆ I := by
    intro k hk
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
    exact hI l (by have := mem_range.mp hl; omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hc ?_)
  · unfold cuts
    rw [sum_image (by intro i _ j _ he; simpa using he), finiteOrbitContribution_def]
    have hS := S.card_le_univ
    rw [Fintype.card_fin] at hS
    cases r with
    | zero => simp
    | succ r =>
      rw [sum_range_succ, Nat.sub_eq_zero_of_le hS, Nat.sub_self, _root_.min_zero]
      simp only [Nat.cast_zero, neg_zero, ite_self, add_zero, Nat.succ_sub_one, WithTop.coe_sum]
      apply sum_le_sum
      intro l hl
      exact mem_lattice_iff_le_orderTop.mp
        (det_iterate_mem_lattice_at_cut hF hM hback S ha hdef hs ⟨l, by
          have := mem_range.mp hl
          omega⟩)
  · intro k _ h
    have hk : 0 < k ∨ ∀ j : Fin r, k + j.val ≤ 0 := by
      by_cases hp : 0 < k
      · exact .inl hp
      · right
        intro j
        have hn : (-k).toNat ∉ range (r - 1) := fun he ↦
          h (mem_image.mpr ⟨_, he, by omega⟩)
        rw [mem_range] at hn
        omega
    rw [← WithTop.coe_zero, ← mem_lattice_iff_le_orderTop (R := R)]
    exact det_mem_lattice_zero fun i j ↦ iterate_mem hF hM hs j.val k (hk.imp_right (· j)) i

end QPainleve.ToricQConnection
