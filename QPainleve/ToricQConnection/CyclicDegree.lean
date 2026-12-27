/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Rat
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

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Pairwise slope spread with each unordered pair counted once. -/
def slopeSpread (r : ℕ) (s : ℕ → R) : R :=
  ∑ i ∈ range r, ∑ j ∈ range i, |s j - s i|

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_difference (r : ℕ) (s : ℕ → R) :
    2 * ∑ i ∈ range r, (i : R) * s i =
    (r - 1 : R) * ∑ i ∈ range r, s i +
      ∑ i ∈ range r, ∑ j ∈ range i, (s i - s j) := by
  rw [sum_range_sum_range_sub_eq_sum_range_mul, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The order-independent contribution of the slopes to twice the degree bound. -/
theorem sub_slopeSpread_le (r : ℕ) (s : ℕ → R) :
    (r - 1 : R) * ∑ i ∈ range r, s i - slopeSpread r s ≤
      2 * ∑ i ∈ range r, (i : R) * s i := by
  rw [sum_difference, sub_eq_add_neg, add_le_add_iff_left, slopeSpread, ← sum_neg_distrib]
  exact sum_le_sum fun i _ ↦ by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun j _ ↦ by rw [abs_sub_comm]; exact neg_abs_le _

/-- Descending order attains the lower bound. Conversely, every optimal order
is descending, including when a slope occurs several times. -/
theorem sub_slopeSpread_eq_iff (r : ℕ) (s : ℕ → R) :
    (r - 1 : R) * ∑ i ∈ range r, s i - slopeSpread r s =
      2 * ∑ i ∈ range r, (i : R) * s i ↔ AntitoneOn s (Set.Iio r) := by
  rw [sum_difference, sub_eq_add_neg, add_right_inj, slopeSpread, ← sum_neg_distrib]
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

end Slopes
/-- Local determinant estimate for a finite defect. The summation uses the
first `l + 1` columns in the old lattice, with the remaining columns transported.
The last summand is zero for `w ≤ r`. -/
def finiteOrbitContribution (r w : ℕ) (a : ℤ) : ℤ :=
  ∑ l ∈ range r, if 0 < a then ((w - (l + 1) : ℕ) : ℤ)
    else -((min w (r - (l + 1)) : ℕ) : ℤ)

private theorem sum_lost (r w : ℕ) (hw : w ≤ r) :
    2 * ∑ l ∈ range r, ((w - (l + 1) : ℕ) : ℤ) = (w : ℤ) * (w - 1) := by
  rw [← Nat.add_sub_of_le hw, sum_range_add]
  have hz : ∑ l ∈ range (r - w), ((w - (w + l + 1) : ℕ) : ℤ) = 0 :=
    sum_eq_zero fun i _ ↦ by rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
  rw [hz, add_zero]
  have hs := sum_range_id_mul_two w
  simp only [← Nat.sub_sub, show ∀ k : ℕ, w - k - 1 = w - 1 - k by omega, ← Nat.cast_sum]
  rw [sum_range_reflect (fun i ↦ i) w, mul_comm, ← Nat.cast_ofNat (R := ℤ) (n := 2),
    ← Nat.cast_mul, hs, Nat.cast_mul]
  cases w <;> simp

/-- Twice the signed contribution of a complete finite orbit. At a pole the
possible pole count at each cut is the smaller of the multiplicity and the
number of remaining columns, giving a doubled bound of `-w * (2*r - w - 1)`. -/
theorem twice_finiteOrbitContribution {r w : ℕ} (hw : w ≤ r)
    {a : ℤ} (ha : a = 1 ∨ a = -1) :
    2 * finiteOrbitContribution r w a =
      -(w : ℤ) * (r - w) + (r - 1 : ℤ) * (a * w) := by
  rcases ha with rfl | rfl
  · simp only [finiteOrbitContribution, zero_lt_one, ite_true]
    rw [sum_lost r w hw]
    ring
  · simp only [finiteOrbitContribution, not_lt.mpr (show (-1 : ℤ) ≤ 0 by decide), ite_false]
    have hm (l : ℕ) (_ : l ∈ range r) :
        -((min w (r - (l + 1)) : ℕ) : ℤ) = ((w - (r - (l + 1)) : ℕ) : ℤ) - w := by omega
    rw [sum_congr rfl hm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
    have hh : ∑ l ∈ range r, ((w - (r - (l + 1)) : ℕ) : ℤ) =
        ∑ l ∈ range r, ((w - l : ℕ) : ℤ) := by
      simpa only [Nat.sub_sub, add_comm 1] using sum_range_reflect
        (fun l ↦ ((w - l : ℕ) : ℤ)) r
    rw [hh]
    have hx : ∑ l ∈ range r, ((w - l : ℕ) : ℤ) =
        (∑ l ∈ range r, ((w - (l + 1) : ℕ) : ℤ)) + w := by
      have h := sum_range_succ' (fun l ↦ ((w - l : ℕ) : ℤ)) r
      rwa [sum_range_succ, Nat.sub_eq_zero_of_le hw, Nat.cast_zero, add_zero, Nat.sub_zero] at h
    rw [hx, mul_add, sum_lost r w hw]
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
