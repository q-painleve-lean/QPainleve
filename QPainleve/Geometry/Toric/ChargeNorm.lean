/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Determinant.Dual
public import QPainleve.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.BilinearForm.OrderedForm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Order.Extension.Refine
import QPainleve.Algebra.Cluster.ChargeKernel.Index
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# The quadratic form of ordered toric charges

The ordered form is algebraic and allows arbitrary positions. For a fan the
positions must be read in positive cyclic order, as in `relationNorm`.
The determinant term counts each ordered pair once. Moving the cut past a
block changes this term by pairings with the total charge, hence has no effect
on relations. Neither the construction nor the cut calculation needs a fan.
-/

public noncomputable section

namespace QPainleve.Toric

open QuadraticMap

variable {ι N α : Type*} [Fintype ι] [AddCommGroup N] [LinearOrder α]
  (b : Module.Basis (Fin 2) ℤ N) (v : ι → N) (p : ι → α)

local notation "D" => b.detDualEquiv
local notation "V" => Fintype.linearCombination ℤ v

/-- The sum of squares minus the positive-order determinant contribution. -/
def chargeNorm : QuadraticForm ℤ (ι → ℤ) :=
  weightedSumSquares ℤ (fun _ : ι ↦ (1 : ℤ)) -
    ∑ i, ∑ j with p i < p j,
      D (v i) (v j) • proj i j

/-- Express the ordered form as the diagonal form minus the mixed terms. -/
theorem chargeNorm_def :
    chargeNorm b v p =
      weightedSumSquares ℤ (fun _ : ι ↦ (1 : ℤ)) -
        ∑ i, ∑ j with p i < p j, D (v i) (v j) • proj i j := (rfl)

/-- Evaluation with each pair counted once in increasing order of position. -/
@[simp] theorem chargeNorm_apply (x : ι → ℤ) :
    chargeNorm b v p x = (∑ i, x i ^ 2) -
      ∑ i, ∑ j with p i < p j, D (v i) (v j) * x i * x j := by
  simp only [chargeNorm, sub_apply, sum_apply, smul_apply, proj_apply,
    weightedSumSquares_apply, one_mul, _root_.sq, smul_eq_mul, mul_assoc]

/-- Restrict the ordered form to the charge kernel, with the supplied order. -/
def orderedRelationNorm : QuadraticForm ℤ (LinearMap.ker V) :=
  (chargeNorm b v p).comp (LinearMap.ker V).subtype

/-- Restrict the full coefficient form along the kernel inclusion. -/
theorem orderedRelationNorm_def :
    orderedRelationNorm b v p = (chargeNorm b v p).comp (V).ker.subtype := (rfl)

/-- The ordered restriction evaluates on the underlying coefficient vector. -/
@[simp] theorem orderedRelationNorm_apply (x : LinearMap.ker V) :
    orderedRelationNorm b v p x = chargeNorm b v p x.val := (rfl)

private theorem chargeNorm_eq_of_ordered_entries [LinearOrder ι]
    {M : Type*} [AddCommGroup M] (ω : LinearMap.BilinForm ℤ M) (d : ι → M)
    (he : ∀ i j, (if p i < p j then -D (v i) (v j) else 0) =
      if i < j then ω (d i) (d j) else 0) :
    chargeNorm b v p = (ω.orderedForm d).toQuadraticMap := by
  ext x
  rw [chargeNorm_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    LinearMap.BilinForm.orderedForm_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Finset.sum_filter, _root_.sq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [ite_mul, mul_ite, mul_zero, zero_mul, mul_neg, neg_mul, mul_comm, mul_assoc,
    mul_left_comm, neg_ite, neg_zero] using congrArg (fun z ↦ z * x i * x j) (he i j)

/-- At compatible positions the charge norm is the diagonal of the ordered pairing
with the negative determinant. Labels at one position can be ordered arbitrarily. -/
theorem chargeNorm_eq_orderedForm [LinearOrder ι]
    (hp : ∀ i j, D (v i) (v j) ≠ 0 → (p i < p j ↔ i < j)) :
    chargeNorm b v p = (LinearMap.BilinForm.orderedForm (-(D).toLinearMap) v).toQuadraticMap := by
  apply chargeNorm_eq_of_ordered_entries
  intro i j
  by_cases hd : D (v i) (v j) = 0
  · simp only [hd, LinearMap.neg_apply, LinearEquiv.coe_toLinearMap, neg_zero, ite_self]
  simp only [hp i j hd, LinearMap.neg_apply, LinearEquiv.coe_toLinearMap]

-- An arbitrary label order can tie linearly independent charges. On the free label
-- module mask exactly those determinant entries before refining the ties.
private noncomputable def strictChargePairing [DecidableEq ι] : LinearMap.BilinForm ℤ (ι → ℤ) :=
  Matrix.toBilin' (Matrix.of fun i j ↦ if p i = p j then 0 else -D (v i) (v j))

private theorem strictChargePairing_single [DecidableEq ι] (i j : ι) :
    strictChargePairing b v p (Pi.single i 1) (Pi.single j 1) =
      if p i = p j then 0 else -D (v i) (v j) := by
  rw [strictChargePairing, Matrix.toBilin'_single, Matrix.of_apply]

private theorem chargeNorm_eq_strictChargePairing [DecidableEq ι] {β : Type*} [LinearOrder β]
    (q : ι → β) (h : ∀ i j, D (v i) (v j) ≠ 0 → (p i < p j ↔ q i < q j)) :
    let := TauCeti.refineLinearOrder p
    chargeNorm b v q = ((strictChargePairing b v p).orderedForm
      (fun i ↦ Pi.single i 1)).toQuadraticMap := by
  let := TauCeti.refineLinearOrder p
  apply chargeNorm_eq_of_ordered_entries
  intro i j
  rw [strictChargePairing_single]
  by_cases hd : D (v i) (v j) = 0
  · simp only [hd, neg_zero, ite_self]
  change _ = if (TauCeti.refineLinearOrder p).lt i j then _ else _
  simp only [← h i j hd, TauCeti.refineLinearOrder_lt_iff]
  split_ifs <;> grind

/-- Reading the opposite order and reversing the orientation cancel, even
when tied positions carry linearly independent charges. -/
theorem chargeNorm_reverse (x : ι → ℤ) :
    chargeNorm b v p x = (∑ i, x i ^ 2) +
      ∑ i, ∑ j with p j < p i, D (v i) (v j) * x i * x j := by
  classical
  let := TauCeti.refineLinearOrder p
  let ω := strictChargePairing b v p
  let e (i : ι) : ι → ℤ := Pi.single i 1
  have he : ω.orderedForm e x x = ω.flip.orderedForm (e ∘ OrderDual.ofDual)
      (x ∘ OrderDual.ofDual) (x ∘ OrderDual.ofDual) :=
    LinearMap.BilinForm.orderedForm_comp_orderIso_dual (ι := ιᵒᵈ) (κ := ι)
      ω (e ∘ OrderDual.ofDual) (OrderIso.refl _) _ _
  rw [chargeNorm_eq_strictChargePairing b v p p (fun _ _ _ ↦ Iff.rfl),
    LinearMap.BilinMap.toQuadraticMap_apply, he,
    LinearMap.BilinForm.orderedForm_apply (ι := ιᵒᵈ)]
  simp only [Finset.sum_filter, _root_.sq, Function.comp_apply]
  congr 1
  suffices hh : ∀ i j : ι, (if j < i then x i * x j * ω.flip (e i) (e j) else 0) =
      if p j < p i then D (v i) (v j) * x i * x j else 0 from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hh i j
  intro i j
  have hω : ω.flip (e i) (e j) = if p j = p i then 0 else D (v i) (v j) := by
    change ω (e j) (e i) = _
    rw [strictChargePairing_single, b.detDualEquiv_swap (v j), neg_neg]
  simp only [hω, show j < i ↔ _ from TauCeti.refineLinearOrder_lt_iff p]
  split_ifs <;> grind

/-- If the supported charges are collinear, only the diagonal terms survive. -/
theorem chargeNorm_of_det_eq_zero_on_support (x : ι → ℤ)
    (h : ∀ i j, x i ≠ 0 → x j ≠ 0 → D (v i) (v j) = 0) :
    chargeNorm b v p x = ∑ i, x i ^ 2 := by
  rw [chargeNorm_apply, sub_eq_self]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : x i = 0
  · rw [hi, mul_zero, zero_mul]
  by_cases hj : x j = 0
  · rw [hj, mul_zero]
  rw [h i j hi hj, zero_mul, zero_mul]

/-- An infinite-index image forces all charges to be collinear. -/
theorem chargeNorm_of_index_eq_zero
    (h : (V).range.toAddSubgroup.index = 0) (x : ι → ℤ) :
    chargeNorm b v p x = ∑ i, x i ^ 2 := by
  classical
  have he := ((V).chargeExchangeMatrix_eq_zero_iff_index_range_eq_zero b
    b.detDualEquiv_self b.detDualEquiv_apply_basis_zero_one).mpr h
  have hd (i j : ι) : D (v i) (v j) = 0 := by
    simpa using congrArg (fun M : Matrix ι ι ℤ ↦ M i j) he
  exact chargeNorm_of_det_eq_zero_on_support b v p x fun i j _ _ ↦ hd i j

/-- A nonzero isotropic vector forces the rays to span a finite-index lattice. -/
theorem index_ne_zero_of_chargeNorm_eq_zero {x : ι → ℤ} (hx : x ≠ 0)
    (h : chargeNorm b v p x = 0) : (V).range.toAddSubgroup.index ≠ 0 := by
  intro hi
  rw [chargeNorm_of_index_eq_zero b v p hi, Finset.sum_sq_eq_zero_iff] at h
  exact hx (funext fun i ↦ h i (Finset.mem_univ _))

/-- Difference of two cuts as a pairing of partial charge with total charge.
The integer `c` records which labels cross the cut. -/
theorem chargeNorm_sub_of_cut {β : Type*} [LinearOrder β] (q : ι → β) (c : ι → ℤ)
    (h : ∀ i j, D (v i) (v j) ≠ 0 →
      (if p i < p j then (1 : ℤ) else 0) - (if q i < q j then 1 else 0) = c i - c j)
    (x : ι → ℤ) :
    chargeNorm b v q x - chargeNorm b v p x =
      2 * D (V (c * x)) (V x) := by
  have aux (a d : ι → ℤ) :
      D (V a) (V d) = ∑ i, ∑ j, D (v i) (v j) * a i * d j := by
    classical
    let ω : LinearMap.BilinForm ℤ N := (D).toLinearMap
    have h := Matrix.toBilin'_apply (ω.comp V V).toMatrix' a d
    rw [Matrix.toBilin'_toMatrix'] at h
    simpa only [LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.comp_apply,
      Fintype.linearCombination_apply_single, one_smul, mul_comm (a _), ω,
      LinearEquiv.coe_toLinearMap] using h
  rw [two_mul, ← sub_neg_eq_add, ← b.detDualEquiv_swap, aux, aux,
    chargeNorm_apply, chargeNorm_apply, sub_sub_sub_cancel_left]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hd : D (v i) (v j) = 0
  · simp [hd]
  · have hh := h i j hd
    rw [show c i = ((if p i < p j then (1 : ℤ) else 0) -
      (if q i < q j then 1 else 0)) + c j from eq_add_of_sub_eq hh.symm]
    split_ifs <;> ring

/-- The order on pairs with nonzero determinant is the only order data used by the norm. -/
theorem chargeNorm_congr {β : Type*} [LinearOrder β] (q : ι → β)
    (h : ∀ i j, D (v i) (v j) ≠ 0 → (p i < p j ↔ q i < q j)) :
    chargeNorm b v p = chargeNorm b v q := by
  classical
  rw [chargeNorm_eq_strictChargePairing b v p p (fun _ _ _ ↦ Iff.rfl),
    chargeNorm_eq_strictChargePairing b v p q h]

/-- Starting the order at `a` preserves the norm of every relation. Positions
before `a` come last, in their original order. -/
theorem orderedRelationNorm_rotate {β : Type*} [LinearOrder β] (q : ι → β) (a : α)
    (hq : ∀ i j, D (v i) (v j) ≠ 0 →
      (q i < q j ↔ if (p i < a ↔ p j < a) then p i < p j else p j < a)) :
    orderedRelationNorm b v q = orderedRelationNorm b v p := by
  ext x
  rw [orderedRelationNorm_apply, orderedRelationNorm_apply, ← sub_eq_zero,
    chargeNorm_sub_of_cut b v p q (fun i ↦ if p i < a then 1 else 0)]
  · rw [LinearMap.mem_ker.mp x.property, map_zero, mul_zero]
  · intro i j hd
    have := hq i j hd
    split_ifs <;> grind

section Pairs

variable [DecidableEq ι]

/-- Independent of the cut, the norm along two collinear labels is diagonal. -/
theorem chargeNorm_pair_of_det_eq_zero {i j : ι} (hij : i ≠ j) (h : D (v i) (v j) = 0)
    (a d : ℤ) :
    chargeNorm b v p (Pi.single i a + Pi.single j d) = a ^ 2 + d ^ 2 := by
  rw [chargeNorm_of_det_eq_zero_on_support]
  · have ho := isOrtho_weightedSumSquares_single (fun _ : ι ↦ (1 : ℤ)) hij a d
    rw [isOrtho_def, weightedSumSquares_apply_single, weightedSumSquares_apply_single,
      weightedSumSquares_apply] at ho
    simpa only [one_smul, _root_.sq] using ho
  · have hs' (k : ι) (hk : (Pi.single i a + Pi.single j d : ι → ℤ) k ≠ 0) : k = i ∨ k = j := by
      by_contra! hne
      simp [hne] at hk
    intro k l hk hl
    rcases hs' k hk with rfl | rfl <;> rcases hs' l hl with rfl | rfl <;>
      first | exact b.detDualEquiv_self _ | exact h | rw [b.detDualEquiv_swap, h, neg_zero]

/-- Different labels on the same ray give a root by subtraction. -/
theorem sub_single_root_of_eq {i j : ι} (hij : i ≠ j) (h : v i = v j) :
    Pi.single i 1 - Pi.single j 1 ∈ (V).ker ∧
      chargeNorm b v p (Pi.single i 1 - Pi.single j 1) = 2 := by
  refine ⟨by simp [LinearMap.mem_ker, h], ?_⟩
  have hd : D (v i) (v j) = 0 := h.symm ▸ b.detDualEquiv_self (v i)
  simpa [sub_eq_add_neg, Pi.single_neg] using chargeNorm_pair_of_det_eq_zero b v p hij hd 1 (-1)

/-- Distinct labels on opposite rays give a root by addition. -/
theorem add_single_root_of_neg {i j : ι} (hij : i ≠ j) (h : v i = -v j) :
    Pi.single i 1 + Pi.single j 1 ∈ (V).ker ∧
      chargeNorm b v p (Pi.single i 1 + Pi.single j 1) = 2 := by
  refine ⟨by simp [LinearMap.mem_ker, h], ?_⟩
  have hd : D (v i) (v j) = 0 := by
    rw [h, map_neg, LinearMap.neg_apply, b.detDualEquiv_self, neg_zero]
  simpa using chargeNorm_pair_of_det_eq_zero b v p hij hd 1 1

end Pairs

/-- A nonzero radical class provides the finite-index hypothesis for the
finite free cover of a period fiber. -/
theorem finite_quotient_of_mem_polar_ker {d : (V).ker} (hne : d ≠ 0)
    (hd : d ∈ (orderedRelationNorm b v p).polarBilin.ker) : Finite (N ⧸ (V).range) := by
  rw [← radical_eq_ker_polarBilin_of_isAddTorsionFree] at hd
  exact Nat.finite_of_card_ne_zero (index_ne_zero_of_chargeNorm_eq_zero b v p
    (x := d.val) (fun h ↦ hne (Subtype.ext h)) hd.1)

end QPainleve.Toric
