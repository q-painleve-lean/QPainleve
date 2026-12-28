/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.BigOperators.Associated
import Mathlib.Algebra.Regular.Pow

/-!
# Polynomial roots, products of linear factors and power equations on units

A nonzero integer power of a unit gives a polynomial equation in the unit's
value, after inverting the target when the exponent is negative.
-/

public section

open Polynomial in
/-- Over an integral domain, an equation prescribing a nonzero integer power of a unit has
finitely many solutions. -/
theorem Units.finite_setOf_zpow_eq {R : Type*} [CommRing R] [IsDomain R]
    {n : ℤ} (hn : n ≠ 0) (v : Rˣ) :
    {u : Rˣ | u ^ n = v}.Finite := by
  let w := if 0 ≤ n then v else v⁻¹
  have hp := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)) (w : R)
  refine ((finite_setOfPred_isRoot hp).preimage Units.val_injective.injOn).subset ?_
  intro u hu
  have h : u ^ n.natAbs = w := by
    change u ^ n = v at hu
    cases n with
    | ofNat m => simpa [w] using hu
    | negSucc m => simpa [w, zpow_negSucc] using congrArg Inv.inv hu
  simpa [IsRoot, sub_eq_zero] using congrArg (fun z : Rˣ ↦ (z : R)) h

open Polynomial in
/-- A polynomial that vanishes at points with pairwise regular differences
is divisible by the product of their linear factors. -/
theorem Polynomial.prod_X_sub_C_dvd_of_regular {R ι : Type*} [CommRing R] {s : Finset ι}
    {e : ι → R} {p : R[X]} (he : (s : Set ι).Pairwise fun i j ↦ IsRegular (e i - e j))
    (hp : ∀ i ∈ s, p.eval (e i) = 0) : (∏ i ∈ s, (X - C (e i))) ∣ p := by
  classical
  refine Finset.prod_dvd_of_dvd_cancel_of_forall_dvd (fun i hi y h ↦ ?_)
    fun i hi ↦ dvd_iff_isRoot.mpr (hp i hi)
  rw [dvd_iff_isRoot, IsRoot, eval_mul, eval_prod] at h
  rw [dvd_iff_isRoot, IsRoot]
  have hr : IsRegular (∏ j ∈ s.erase i, (e i - e j)) :=
    IsRegular.prod fun j hj ↦ he hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  apply hr.left
  simpa using h

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] (k l : R) {ι : Type*} [Fintype ι] (t : ι → R)

/-- A scaled product of linear factors with one distinguished root. -/
def quartic : R[X] := C k * ((X - C l) * ∏ i, (X - C (t i)))

/-- Factorized form of the norm. -/
theorem quartic_def : quartic k l t = C k * ((X - C l) * ∏ i, (X - C (t i))) := by rfl

/-- Specialization keeps the distinguished factor and maps each of the other roots. -/
@[simp] theorem map_quartic {S : Type*} [CommRing S] (φ : R →+* S) :
    (quartic k l t).map φ = quartic (φ k) (φ l) (φ ∘ t) := by
  simp [quartic_def, Polynomial.map_prod, Function.comp_def]

@[simp] theorem eval_quartic_mark : (quartic k l t).eval l = 0 := by
  simp [quartic_def, eval_prod]

@[simp] theorem eval_quartic_zero : (quartic k l t).eval 0 = k * (-l * ∏ i, -t i) := by
  simp [quartic_def, eval_prod]

/-- Adjoining the distinguished root gives a single product indexed by a disjoint sum. -/
theorem X_sub_C_mul_prod_X_sub_C_eq_prod_sum (l : R) (t : ι → R) :
    (X - C l) * ∏ i, (X - C (t i)) =
      ∏ i, (X - C (Sum.elim (fun _ : Unit ↦ l) t i)) := by
  rw [Fintype.prod_sum_type]
  simp

/-- The degree is bounded by the number of linear factors even if the scalar vanishes. -/
theorem natDegree_quartic_le : (quartic k l t).natDegree ≤ 1 + Fintype.card ι := by
  nontriviality R
  rw [quartic_def, X_sub_C_mul_prod_X_sub_C_eq_prod_sum]
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_finsetProd_X_sub_C_eq_card]
  simp

/-- The coefficient at the number of roots equals the scalar. -/
@[simp] theorem coeff_quartic : (quartic k l t).coeff (1 + Fintype.card ι) = k := by
  nontriviality R
  rw [quartic_def, X_sub_C_mul_prod_X_sub_C_eq_prod_sum, coeff_C_mul]
  have h := (monic_prod_X_sub_C (Sum.elim (fun _ : Unit ↦ l) t) Finset.univ).coeff_natDegree
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_sum,
    Fintype.card_unit] at h
  rw [h, mul_one]

end Polynomial
