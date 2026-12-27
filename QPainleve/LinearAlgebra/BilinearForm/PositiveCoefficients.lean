/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.LinearAlgebra.BilinearForm.Hom
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Positive coefficients in a connected intersection configuration

Cut the support at the nonpositive coefficients. The negative part is orthogonal
to the total and its square is nonnegative by the off-diagonal signs.
A form of positive index one forces that part to pair to zero everywhere,
contradicting any edge out of its support. The same edge argument excludes zeroes.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {ι R M : Type*} [Fintype ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] {B : BilinForm R M} {D : ι → M} {a : ι → R}

/-- A zero coefficient next to a positive one forces positive pairing with the
total combination when the coefficients and off-diagonal entries are nonnegative. -/
theorem pairing_pos_of_zero_coeff_of_neighbor {i j : ι}
    (hoff : ∀ k, i ≠ k → 0 ≤ B (D i) (D k))
    (ha : ∀ i, 0 ≤ a i) (hi : a i = 0) (hj : 0 < a j) (hij : 0 < B (D i) (D j)) :
    0 < B (D i) (∑ j, a j • D j) := by
  rw [map_sum]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · by_cases hk : i = k
    · simp [← hk, hi]
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (ha k) (hoff k hk)
  · rw [map_smul, smul_eq_mul]
    exact mul_pos hj hij

/-- In a connected family with nonnegative off-diagonal pairings, consider
a combination with some positive coefficient and nonnegative degrees. Suppose a positive
degree forces a positive coefficient and the orthogonal to the total has
negative square away from the radical. Then every coefficient is positive. -/
theorem pos_coeff_of_connected_of_nonneg_pairings
    (hoff : ∀ i j, i ≠ j → 0 ≤ B (D i) (D j))
    (hconn : ∀ S : Set ι, S.Nonempty → S ≠ Set.univ →
      ∃ i ∈ S, ∃ j ∉ S, 0 < B (D i) (D j))
    (hdeg : ∀ i, 0 ≤ B (D i) (∑ j, a j • D j))
    (hpos : ∀ i, 0 < B (D i) (∑ j, a j • D j) → 0 < a i)
    (hex : ∃ k, 0 < a k)
    (hindex : ∀ x, B x (∑ j, a j • D j) = 0 → 0 ≤ B x x → ∀ i, B (D i) x = 0)
    (i : ι) : 0 < a i := by
  let δ := ∑ j, a j • D j
  obtain ⟨k, hk⟩ := hex
  let E := ∑ j, (a j)⁻ • D j
  have hE : B E δ = 0 := by
    rw [BilinForm.sum_left]
    apply Finset.sum_eq_zero
    intro j _
    rw [BilinForm.smul_left]
    rcases le_total 0 (a j) with hh | hh
    · rw [negPart_eq_zero.mpr hh, zero_mul]
    · have hzero := le_antisymm (le_of_not_gt (mt (hpos j) hh.not_gt)) (hdeg j)
      exact mul_eq_zero_of_right _ hzero
  have hEE : 0 ≤ B E E := by
    have hh : 0 ≤ B E (δ + E) := by
      let A := Matrix.of fun i j ↦ B (D i) (D j)
      have hh := Matrix.posPart_dotProduct_mulVec_negPart_nonpos (A := -A)
        (fun i j h ↦ neg_nonpos.mpr (hoff i j h)) (-a)
      rw [posPart_neg, negPart_neg, Matrix.neg_mulVec, dotProduct_neg, neg_nonpos] at hh
      have hsum : δ + E = ∑ j, (a j)⁺ • D j := by
        dsimp only [δ, E]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_smul, eq_sub_iff_add_eq.mp (posPart_sub_negPart (a j)).symm]
      rw [hsum, BilinForm.sum_left]
      simp_rw [BilinForm.smul_left]
      simpa only [BilinForm.sum_right,
        BilinForm.smul_right, dotProduct, Matrix.mulVec, A, Matrix.of_apply,
        Pi.posPart_apply, Pi.negPart_apply, mul_comm] using hh
    rwa [BilinForm.add_right, hE, zero_add] at hh
  have h0 := hindex E hE hEE
  have ha (j) : 0 ≤ a j := by
    by_contra! hj
    obtain ⟨p, hp, q, hq, hpq⟩ := hconn {i | 0 ≤ a i} ⟨k, hk.le⟩
      (fun he ↦ hj.not_ge (show j ∈ {i | 0 ≤ a i} from he.symm ▸ Set.mem_univ j))
    have hu : (a p)⁻ = 0 := negPart_eq_zero.mpr hp
    have hv : 0 < (a q)⁻ := negPart_pos (not_le.mp hq)
    exact (pairing_pos_of_zero_coeff_of_neighbor (a := fun j ↦ (a j)⁻) (hoff p)
      (fun _ ↦ negPart_nonneg _) hu hv hpq).ne (h0 p).symm
  by_contra! hi
  obtain ⟨p, hp, q, hq, hpq⟩ := hconn {i | a i = 0} ⟨i, le_antisymm hi (ha i)⟩
    (fun he ↦ hk.ne (show a k = 0 from show k ∈ {i | a i = 0} from he.symm ▸ Set.mem_univ k).symm)
  exact (show a p = 0 from hp).not_gt (hpos p
    (pairing_pos_of_zero_coeff_of_neighbor (hoff p) ha hp (lt_of_le_of_ne (ha q) (Ne.symm hq)) hpq))

end LinearMap.BilinForm
