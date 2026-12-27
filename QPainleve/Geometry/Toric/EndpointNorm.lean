/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm

/-!
# Endpoint form of a toric relation norm

Splitting the angular order at the first axis puts every ray in one of two
half-turns. For a balanced family the cross term is zero. Absolute determinants
then count each unordered pair twice, even in the presence of ties.
-/

public section

open Finset

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] (b : Module.Basis (Fin 2) ℤ N)

local notation "D" => b.detDualEquiv

private noncomputable def shiftedAngle (x : N) : ℝ :=
  if chargeAngle b x ≤ Real.pi then chargeAngle b x + 2 * Real.pi else chargeAngle b x

private theorem shiftedAngle_lt_iff (x y : N) :
    shiftedAngle b x < shiftedAngle b y ↔
      if (chargeAngle b x ≤ Real.pi ↔ chargeAngle b y ≤ Real.pi) then
        chargeAngle b x < chargeAngle b y else chargeAngle b y ≤ Real.pi := by
  have hx := chargeAngle_bounds b x
  have hy := chargeAngle_bounds b y
  unfold shiftedAngle
  split_ifs <;> grind

private theorem ordered_det_add_swap (x y : N) :
    (if chargeAngle b x < chargeAngle b y then D x y else 0) +
      (if shiftedAngle b y < shiftedAngle b x then D y x else 0) =
      (if (0 ≤ b.equivFun x 1 ↔ 0 ≤ b.equivFun y 1) then |D x y| else 0) := by
  simp only [shiftedAngle_lt_iff, chargeAngle_le_pi_iff]
  by_cases hs : 0 ≤ b.equivFun x 1 ↔ 0 ≤ b.equivFun y 1
  · rw [ite_eq_left hs]
    simp only [hs.symm, ite_true]
    rcases lt_trichotomy (chargeAngle b x) (chargeAngle b y) with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero,
        abs_of_nonneg (detDualEquiv_nonneg_of_chargeAngle_le b hs h.le)]
    · simp [h, detDualEquiv_eq_zero_of_chargeAngle_eq b h]
    · have hd := detDualEquiv_nonneg_of_chargeAngle_le b hs.symm h.le
      rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add, ← abs_of_nonneg hd,
        b.detDualEquiv_swap, abs_neg]
  · rw [ite_eq_right hs, b.detDualEquiv_swap y x]
    simp only [← chargeAngle_le_pi_iff]
    rw [← chargeAngle_le_pi_iff, ← chargeAngle_le_pi_iff] at hs
    split_ifs <;> grind

variable [Fintype ι] (v : ι → N)

/-- The absolute determinant expression for a relation. Cross terms vanish
by invariance under the cut just after the negative horizontal axis. -/
theorem twice_relationNorm_eq_sum_abs_det (w : (Fintype.linearCombination ℤ v).ker) :
    2 * relationNorm b v w = 2 * ∑ i, w.val i ^ 2 -
      ∑ i, ∑ j, if (0 ≤ b.equivFun (v i) 1 ↔ 0 ≤ b.equivFun (v j) 1)
        then |D (v i) (v j)| * w.val i * w.val j else 0 := by
  let p := chargeAngle b ∘ v
  let q := shiftedAngle b ∘ v
  have hcut : orderedRelationNorm b v p = orderedRelationNorm b v q := by
    apply orderedRelationNorm_rotate b v q p (2 * Real.pi)
    intro i j _
    have hi := chargeAngle_bounds b (v i)
    have hj := chargeAngle_bounds b (v j)
    simp only [p, q, Function.comp_apply, shiftedAngle_lt_iff]
    unfold shiftedAngle
    split_ifs <;> grind
  have hw := DFunLike.congr_fun hcut.symm w
  rw [orderedRelationNorm_apply, orderedRelationNorm_apply] at hw
  rw [relationNorm_apply, two_mul, two_mul]
  change chargeNorm b v p w.val + chargeNorm b v p w.val = _
  conv_lhs => rhs; rw [← hw, chargeNorm_apply]
  rw [chargeNorm_apply, sub_add_sub_comm, sub_right_inj]
  simp only [sum_filter, p, q, Function.comp_apply]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simpa only [add_mul, ite_mul, zero_mul, mul_right_comm (D (v j) (v i)) (w.val j)] using
    congrArg (fun z : ℤ ↦ z * w.val i * w.val j) (ordered_det_add_swap b (v i) (v j))

private theorem endpoint_pair (x y : N) :
    (if (0 ≤ b.equivFun x 1 ↔ 0 ≤ b.equivFun y 1) then |D x y| else 0) =
      (if 0 < b.equivFun x 1 * b.equivFun y 1 then |D x y| else 0) +
      (if b.equivFun x 1 = 0 then |b.equivFun x 0| else 0) *
        (if 0 < b.equivFun y 1 then b.equivFun y 1 else 0) +
      (if b.equivFun y 1 = 0 then |b.equivFun y 0| else 0) *
        (if 0 < b.equivFun x 1 then b.equivFun x 1 else 0) := by
  have he : D x y = b.equivFun x 0 * b.equivFun y 1 - b.equivFun x 1 * b.equivFun y 0 := by
    simpa only [Module.Basis.detDualEquiv_pi_basisFun, RingHom.id_apply, Function.comp_apply]
      using (b.detDualEquiv_map_equivFun (RingHom.id ℤ) x y).symm
  rw [he]
  generalize b.equivFun x 1 = sx, b.equivFun y 1 = sy
  rcases lt_trichotomy sx 0 with hx | hx | hx <;>
    rcases lt_trichotomy sy 0 with hy | hy | hy
  · rw [ite_eq_left (mul_pos_of_neg_of_neg hx hy)]
    simp [hx.not_ge, hy.not_ge, hx.ne, hy.ne]
  · simp [hx.not_ge, hx.ne, hx.not_gt, hy]
  · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le hy.le))]
    simp [hx.not_ge, hx.ne, hy.le, hy.ne']
  · simp [hx, hy.not_ge, hy.not_gt]
  · simp [hx, hy]
  · simp [hx, hy, hy.le, abs_mul, abs_of_pos hy]
  · rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le hy.le))]
    simp [hy.not_ge, hy.ne, hx.le, hx.ne']
  · simp [hy, hx, hx.le, abs_mul, abs_of_pos hx, mul_comm]
  · rw [ite_eq_left (mul_pos hx hy)]
    simp [hx.le, hy.le, hx.ne', hy.ne']

/-- Twice the relation norm is the doubled diagonal contribution, less the
two ordered endpoint sums and twice the finite-orbit correction. The first
factor in that correction is the positive endpoint rank. The second sums
the horizontal multiplicities, weighted by the absolute horizontal coordinate.
For primitive horizontal labels this weight is one. -/
theorem twice_relationNorm_eq_endpoint_terms (w : (Fintype.linearCombination ℤ v).ker) :
    2 * relationNorm b v w = 2 * ∑ i, w.val i ^ 2 -
      (∑ i, ∑ j, if 0 < b.equivFun (v i) 1 * b.equivFun (v j) 1
        then |D (v i) (v j)| * w.val i * w.val j else 0) -
      2 * (∑ i with 0 < b.equivFun (v i) 1, b.equivFun (v i) 1 * w.val i) *
        ∑ i with b.equivFun (v i) 1 = 0, |b.equivFun (v i) 0| * w.val i := by
  rw [twice_relationNorm_eq_sum_abs_det, sub_sub, sub_right_inj]
  let r (i : ι) := if 0 < b.equivFun (v i) 1 then b.equivFun (v i) 1 else 0
  let g (i : ι) := if b.equivFun (v i) 1 = 0 then |b.equivFun (v i) 0| else 0
  have cross : (2 * ∑ i with 0 < b.equivFun (v i) 1, b.equivFun (v i) 1 * w.val i) *
        ∑ i with b.equivFun (v i) 1 = 0, |b.equivFun (v i) 0| * w.val i =
      ∑ i, ∑ j, (g i * r j + g j * r i) * w.val i * w.val j := by
    have er : (∑ i with 0 < b.equivFun (v i) 1, b.equivFun (v i) 1 * w.val i) =
        ∑ i, r i * w.val i := by simp only [r, ite_mul, zero_mul, sum_filter]
    have eg : (∑ i with b.equivFun (v i) 1 = 0, |b.equivFun (v i) 0| * w.val i) =
        ∑ i, g i * w.val i := by simp only [g, ite_mul, zero_mul, sum_filter]
    rw [er, eg]
    rw [mul_assoc, two_mul, sum_mul_sum]
    conv_lhs => lhs; rw [sum_comm]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  rw [cross]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold g r
  simpa only [add_mul, ite_mul, zero_mul, add_assoc] using
    congrArg (fun z : ℤ ↦ z * w.val i * w.val j) (endpoint_pair b (v i) (v j))

/-- Local index expression for primitive horizontal labels. Every nonhorizontal label
contributes its square, and each unordered pair at the same endpoint contributes
the absolute determinant. The finite-site correction for weight `wᵢ` and rank
`r` is `wᵢ (r - wᵢ)`. All weights may be signed. -/
theorem twice_relationNorm_eq_index_terms
    (w : (Fintype.linearCombination ℤ v).ker)
    (hw : ∀ i, w.val i ≠ 0 → b.equivFun (v i) 1 = 0 → |b.equivFun (v i) 0| = 1) :
    let r := ∑ i with 0 < b.equivFun (v i) 1, b.equivFun (v i) 1 * w.val i
    2 * relationNorm b v w = 2 * ∑ i with b.equivFun (v i) 1 ≠ 0, w.val i ^ 2 -
      (∑ i, ∑ j, if 0 < b.equivFun (v i) 1 * b.equivFun (v j) 1
        then |D (v i) (v j)| * w.val i * w.val j else 0) -
      2 * ∑ i with b.equivFun (v i) 1 = 0, w.val i * (r - w.val i) := by
  intro r
  let s := univ.filter fun i ↦ b.equivFun (v i) 1 = 0
  have he : (∑ i ∈ s, |b.equivFun (v i) 0| * w.val i) = ∑ i ∈ s, w.val i :=
    sum_congr rfl fun i hi ↦ by
      by_cases h : w.val i = 0
      · simp [h]
      · rw [hw i h (mem_filter.mp hi).2, one_mul]
  have hs : (∑ i ∈ s, w.val i * (r - w.val i)) =
      r * (∑ i ∈ s, w.val i) - ∑ i ∈ s, w.val i ^ 2 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sq, mul_comm r]
  rw [twice_relationNorm_eq_endpoint_terms, he, hs,
    ← sum_filter_add_sum_filter_not univ (fun i ↦ b.equivFun (v i) 1 = 0) (fun i ↦ w.val i ^ 2)]
  unfold r s
  ring

end QPainleve.Toric
