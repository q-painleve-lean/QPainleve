/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Numerical degree bound for cyclic sections

A column of index `i` pays `i` times its assigned slope. The absolute pairwise
differences give a lower bound attained precisely in descending slope order.
The finite orbit contributes a different signed sum at zeros and poles. Balance
cancels the linear terms, leaving the index expression of §3.2.
-/

public section

open Finset

namespace QPainleve.ToricQConnection

section Slopes

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- Pairwise slope spread with each unordered pair counted once. -/
def slopeSpread (r : ℕ) (s : ℕ → R) : R :=
  ∑ i ∈ range r, ∑ j ∈ range i, |s j - s i|

/-- Expand the spread as the sum over unordered pairs. -/
theorem slopeSpread_def (r : ℕ) (s : ℕ → R) :
    slopeSpread r s = ∑ i ∈ range r, ∑ j ∈ range i, |s j - s i| := (rfl)

@[simp] theorem slopeSpread_zero (s : ℕ → R) : slopeSpread 0 s = 0 := by
  simp [slopeSpread]

variable [IsOrderedAddMonoid R]

/-- The order-independent contribution of the slopes to twice the degree bound. -/
theorem sub_slopeSpread_le (r : ℕ) (s : ℕ → R) :
    (r - 1 : R) * ∑ i ∈ range r, s i - slopeSpread r s ≤
      2 * ∑ i ∈ range r, (i : R) * s i := by
  rw [two_mul_sum_range_mul_eq_add_sum_range_sub, sub_eq_add_neg,
    add_le_add_iff_left, slopeSpread, ← sum_neg_distrib]
  exact sum_le_sum fun i _ ↦ by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun j _ ↦ by rw [abs_sub_comm]; exact neg_abs_le _

/-- Descending order attains the lower bound. Conversely, every optimal order
is descending, including when a slope occurs several times. -/
theorem sub_slopeSpread_eq_iff (r : ℕ) (s : ℕ → R) :
    (r - 1 : R) * ∑ i ∈ range r, s i - slopeSpread r s =
      2 * ∑ i ∈ range r, (i : R) * s i ↔ AntitoneOn s (Set.Iio r) := by
  rw [two_mul_sum_range_mul_eq_add_sum_range_sub, sub_eq_add_neg,
    add_right_inj, slopeSpread, ← sum_neg_distrib]
  have h (i j : ℕ) : -|s j - s i| ≤ s i - s j := by rw [abs_sub_comm]; exact neg_abs_le _
  simp_rw [← sum_neg_distrib, sum_eq_sum_iff_of_le (fun i _ ↦ sum_le_sum fun j _ ↦ h i j),
    sum_eq_sum_iff_of_le (fun j _ ↦ h _ j)]
  rw [antitoneOn_iff_forall_lt]
  constructor
  · intro hs i _ j hj hij
    have hh := hs j (mem_range.mpr hj) i (mem_range.mpr hij)
    have hn := congrArg Neg.neg hh
    rw [neg_neg, neg_sub, abs_eq_self] at hn
    exact sub_nonneg.mp hn
  · intro hs i hi j hj
    have hji := mem_range.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr (hs (hji.trans (mem_range.mp hi)) (mem_range.mp hi) hji)),
      neg_sub]

/-- Twice the slope spread is the double sum over all ordered pairs.
The diagonal contributes zero. -/
theorem twice_slopeSpread (r : ℕ) (p : ℕ → R) :
    2 * slopeSpread r p = ∑ i ∈ range r, ∑ j ∈ range r, |p j - p i| := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [slopeSpread_def] at ih ⊢
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, sub_self, abs_zero, add_zero]
    rw [show (∑ i ∈ range r, |p r - p i|) = ∑ i ∈ range r, |p i - p r| from
      sum_congr rfl fun _ _ ↦ abs_sub_comm ..]
    rw [two_mul, add_assoc]

/-- The order-independent slope bound applies to each assignment of slopes
to columns, including repeated or negative slopes. -/
theorem sub_slopeSpread_le_perm (r : ℕ) (p : ℕ → R) (σ : Equiv.Perm (Fin r)) :
    (r - 1 : R) * ∑ i ∈ range r, p i - slopeSpread r p ≤
      2 * ∑ i : Fin r, (i.val : R) * p (σ i) := by
  let s (i : ℕ) := if h : i < r then p (σ ⟨i, h⟩) else 0
  have hs (i : Fin r) : s i = p (σ i) := dite_eq_left i.isLt
  have hsum : ∑ i ∈ range r, s i = ∑ i ∈ range r, p i := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [hs]
    exact Equiv.sum_comp σ (fun i ↦ p i.val)
  have he (f : ℕ → R) : 2 * slopeSpread r f =
      ∑ i : Fin r, ∑ j : Fin r, |f j - f i| := by
    rw [twice_slopeSpread, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ ↦ (Fin.sum_univ_eq_sum_range (fun j ↦ |f j - f i|) r).symm
  have ht : slopeSpread r s = slopeSpread r p := by
    have hh : 2 * slopeSpread r s = 2 * slopeSpread r p := by
      rw [he, he]
      simp only [hs]
      exact Fintype.sum_equiv σ _ _ fun i ↦ Equiv.sum_comp σ (fun j ↦ |p j.val - p (σ i)|)
    rw [two_mul, two_mul] at hh
    exact le_antisymm (le_of_not_gt fun h ↦ (add_lt_add h h).ne hh.symm)
      (le_of_not_gt fun h ↦ (add_lt_add h h).ne hh)
  have h := sub_slopeSpread_le r s
  rw [hsum, ht] at h
  conv_rhs at h => rw [← Fin.sum_univ_eq_sum_range]
  simpa only [hs] using h

end Slopes
/-- Local determinant estimate for a finite defect. The summation uses the
first `l + 1` columns in the old lattice, with the remaining columns transported.
The last summand is zero for `w ≤ r`. -/
def finiteOrbitContribution (r w : ℕ) (a : ℤ) : ℤ :=
  ∑ l ∈ range r, if 0 < a then ((w - (l + 1) : ℕ) : ℤ)
    else -((min w (r - (l + 1)) : ℕ) : ℤ)

/-- Expand the orbit contribution as a sum over cuts. -/
theorem finiteOrbitContribution_def (r w : ℕ) (a : ℤ) :
    finiteOrbitContribution r w a =
      ∑ l ∈ range r, if 0 < a then ((w - (l + 1) : ℕ) : ℤ)
        else -((min w (r - (l + 1)) : ℕ) : ℤ) := (rfl)

@[simp] theorem finiteOrbitContribution_zero_rank (w : ℕ) (a : ℤ) :
    finiteOrbitContribution 0 w a = 0 := by simp [finiteOrbitContribution]

@[simp] theorem finiteOrbitContribution_zero_defect (r : ℕ) (a : ℤ) :
    finiteOrbitContribution r 0 a = 0 := by simp [finiteOrbitContribution]

/-- Twice the signed contribution of a complete finite orbit. At a pole the
possible pole count at each cut is the smaller of the multiplicity and the
number of remaining columns, giving a doubled bound of `-w * (2*r - w - 1)`. -/
theorem twice_finiteOrbitContribution {r w : ℕ} (hw : w ≤ r)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    2 * finiteOrbitContribution r w a =
      -(w : ℤ) * (r - w) + (r - 1 : ℤ) * (a * w) := by
  have hm := two_mul_sum_range_min_eq_of_le (R := ℤ) hw
  rcases ha with rfl | rfl
  · simp only [finiteOrbitContribution, zero_lt_one, ite_true]
    have h := sum_min_add_sum_tsub (range r) (fun _ ↦ w) (fun l ↦ l + 1)
    have hshift := sum_range_succ' (fun l ↦ min w l) r
    rw [sum_range_succ, min_eq_left hw, min_eq_right (Nat.zero_le _), add_zero] at hshift
    rw [← hshift, sum_const, card_range, smul_eq_mul] at h
    have hz := congrArg (Nat.cast (R := ℤ)) h
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hz
    linarith only [hm, hz]
  · simp only [finiteOrbitContribution, not_lt.mpr (show (-1 : ℤ) ≤ 0 by decide), ite_false]
    rw [sum_neg_distrib, mul_neg]
    have hreflect := sum_range_reflect (fun l ↦ ((min w l : ℕ) : ℤ)) r
    simp only [Nat.sub_sub, add_comm 1] at hreflect
    rw [hreflect, hm]
    ring

/-- Cyclic degree estimate from endpoint and orbit orders. `p` and `n` are the two
lists of slopes, including repetitions, in their actual column orders. The constants
`P` and `N` are the endpoint sums of squares of the multiplicities. At infinity
the extra `r` in the doubled bound records the twist by minus infinity.

The left side specializes to the length expression of §3.2. Identifying that
expression with `Q(w)` needs the geometric comparison with the cyclic order.
The integer `shift` accommodates arbitrary lattice modifications. -/
theorem cyclic_degree_bound {ι : Type*} [Fintype ι] (r : ℕ) (p n : ℕ → ℚ)
    (w : ι → ℕ) (a : ι → ℤ) (hw : ∀ i, w i ≤ r) (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hbal : ∑ i ∈ range r, p i + ∑ i ∈ range r, n i + ∑ i, (a i : ℚ) * w i = 0)
    (P N : ℤ) (d₀ dInf shift degree : ℤ)
    (h₀ : (P : ℚ) - r + 2 * ∑ i ∈ range r, (i : ℚ) * p i ≤ 2 * d₀)
    (hinf : (N : ℚ) + r + 2 * ∑ i ∈ range r, (i : ℚ) * n i ≤ 2 * dInf)
    (hdeg : d₀ + dInf + ∑ i, finiteOrbitContribution r (w i) (a i) ≤ degree - shift) :
    (P : ℚ) + N - slopeSpread r p - slopeSpread r n -
      ∑ i, (w i : ℚ) * (r - w i) ≤ 2 * ((degree : ℚ) - shift) := by
  have hfin : 2 * (∑ i, (finiteOrbitContribution r (w i) (a i) : ℚ)) =
      -(∑ i, (w i : ℚ) * (r - w i)) + (r - 1 : ℚ) * ∑ i, (a i : ℚ) * w i := by
    rw [mul_sum, ← sum_neg_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← neg_mul]
    exact_mod_cast twice_finiteOrbitContribution (hw i) (ha i)
  have he : (d₀ : ℚ) + dInf + ∑ i, (finiteOrbitContribution r (w i) (a i) : ℚ) ≤
      (degree : ℚ) - shift := by exact_mod_cast hdeg
  linarith only [h₀, hinf, sub_slopeSpread_le r p, sub_slopeSpread_le r n, hfin, he,
    congrArg (fun x : ℚ ↦ (r - 1 : ℚ) * x) hbal]

end QPainleve.ToricQConnection
