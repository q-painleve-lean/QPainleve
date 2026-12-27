/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Projection rank of a balanced configuration of labelled rays

The signed base degree splits the balancing equation into equal rank sums
at zero and infinity.
-/

public section

open Module Finset

namespace QPainleve.Toric

variable {ι N : Type*} [Fintype ι] [AddCommGroup N] (v : ι → N)
    (w : ι → ℕ) (x : Dual ℤ N)

/-- The rank at the zero end, counting copies of each endpoint block. -/
def projectionRank : ℕ := ∑ i, (x (v i)).toNat * w i

theorem projectionRank_def :
    projectionRank v w x = ∑ i, (x (v i)).toNat * w i := (rfl)

/-- Positivity requires just one positive-degree label with positive weight. -/
theorem projectionRank_pos_iff :
    0 < projectionRank v w x ↔ ∃ i, 0 < x (v i) ∧ 0 < w i := by
  rw [projectionRank, sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp

/-- The rank is the sum of the positive parts of the weighted projections. -/
theorem projectionRank_eq_sum_max :
    (projectionRank v w x : ℤ) = ∑ i, max (x (v i) * w i) 0 := by
  simp [projectionRank, Int.ofNat_toNat, max_mul_of_nonneg]

/-- The rank sums include only labels whose projection is positive. -/
theorem projectionRank_eq_sum :
    (projectionRank v w x : ℤ) = ∑ i with 0 < x (v i), x (v i) * w i := by
  rw [projectionRank, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs with h
  · simp [Int.toNat_of_nonneg h.le]
  · simp [Int.toNat_eq_zero.mpr (le_of_not_gt h)]

variable {v w}

/-- Projecting the balancing equation along any character gives a zero scalar sum. -/
theorem sum_projection_eq_zero (h : ∑ i, w i • v i = 0) :
    ∑ i, x (v i) * w i = 0 := by
  simpa [map_nsmul, nsmul_eq_mul, mul_comm] using congrArg x h

/-- Twice the rank equals the sum of all endpoint block sizes. -/
theorem two_mul_projectionRank (h : ∑ i, x (v i) * w i = 0) :
    2 * projectionRank v w x = ∑ i, (x (v i)).natAbs * w i := by
  apply Int.ofNat_injective
  simpa [projectionRank_eq_sum_max, abs_mul, two_mul] using
    two_nsmul_sum_max_eq_sum_abs univ _ h

/-- Equality of the endpoint ranks already follows from the projected balance. -/
@[simp]
theorem projectionRank_neg (h : ∑ i, x (v i) * w i = 0) :
    projectionRank v w (-x) = projectionRank v w x := by
  apply Int.ofNat_injective
  simpa [projectionRank_eq_sum_max] using sum_max_neg_eq_sum_max univ _ h

/-- The signed sum at infinity agrees with the rank at zero. -/
theorem projectionRank_eq_neg_sum (h : ∑ i, x (v i) * w i = 0) :
    (projectionRank v w x : ℤ) = -(∑ i with x (v i) < 0, x (v i) * w i) := by
  rw [← projectionRank_neg x h, projectionRank_eq_sum]
  simp

/-- Under projected balance, nonzero weight on either side suffices for positivity. -/
theorem projectionRank_pos_iff_of_sum_eq_zero (h : ∑ i, x (v i) * w i = 0) :
    0 < projectionRank v w x ↔ ∃ i, x (v i) ≠ 0 ∧ 0 < w i := by
  rw [← Nat.mul_pos_iff_of_pos_left (show 0 < 2 by decide), two_mul_projectionRank x h,
    sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  simp [Int.natAbs_pos]

/-- For positive weights the rank is positive whenever the rays span a finite-index sublattice
and the base character is nonzero. -/
theorem projectionRank_pos (h : ∑ i, w i • v i = 0)
    (hw : ∀ i, 0 < w i) (hs : (Submodule.span ℤ (Set.range v)).toAddSubgroup.index ≠ 0)
    (hx : x ≠ 0) :
    0 < projectionRank v w x := by
  have he : ∃ i, x (v i) ≠ 0 := by
    by_contra! hzero
    apply hx
    have hker : Submodule.span ℤ (Set.range v) ≤ LinearMap.ker x :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hzero i)
    apply LinearMap.ext
    intro u
    obtain ⟨n, hn, _, hnu⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero hs u
    have hu : x (n • u) = 0 := hker hnu
    rw [map_nsmul] at hu
    exact (smul_eq_zero.mp hu).resolve_left hn.ne'
  obtain ⟨i, hi⟩ := he
  exact (projectionRank_pos_iff_of_sum_eq_zero x (sum_projection_eq_zero x h)).mpr ⟨i, hi, hw i⟩

end QPainleve.Toric
