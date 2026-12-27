/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Determinant balance from local orders

The order of the reciprocal determinant at each endpoint is the sum of the signed
exponents of the corresponding blocks. At a finite nonzero place the signed
multiplicities add, even when centres coincide. On the projective line the
finite orders already determine the principal divisor. Its order at infinity
then forces the first coordinate balance in §3.3.
-/

public section

open scoped RatFunc Polynomial
open TauCeti TauCeti.AlgebraicGeometry Polynomial Finset

namespace QPainleve.ToricQConnection

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Recover the first coordinate balance and the principal divisor used in
`determinant_period` from the local orders of the reciprocal determinant.
Signed multiplicities and repeated finite centres are allowed. -/
theorem determinant_balance_of_orders (a b w : ι → ℤ) (t : ι → Kˣ) (f : (RatFunc K)ˣ)
    (h₀ : (Place.adicOfIrreducible (irreducible_X (R := K))).ord (f : RatFunc K) =
      ∑ i, if 0 < b i then a i * w i else 0)
    (hinf : (Place.infty K).ord (f : RatFunc K) = ∑ i, if b i < 0 then a i * w i else 0)
    (hfin : ∀ P : Place K (RatFunc K), P ≠ Place.adicOfIrreducible irreducible_X →
      P ≠ Place.infty K → P.ord (f : RatFunc K) =
        ∑ i, (if b i = 0 then a i * w i else 0) *
          P.ord (RatFunc.X - RatFunc.C (↑(t i ^ (-a i)) : K))) :
    (∑ i, a i * w i = 0) ∧
      Divisor.principal (IsFunctionField.ratFunc K) f =
        (∑ i, if 0 < b i then a i * w i else 0) • Divisor.principal (IsFunctionField.ratFunc K)
          (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) +
        ((∑ i, (if b i = 0 then a i * w i else 0) • WeilDivisor.ofPoint (Place.adicOfIrreducible
          (irreducible_X_sub_C (↑(t i ^ (-a i)) : K)))) -
          (∑ i, if b i = 0 then a i * w i else 0) • WeilDivisor.ofPoint (Place.infty K)) := by
  let e := ∑ i, if 0 < b i then a i * w i else 0
  let m := fun i ↦ if b i = 0 then a i * w i else 0
  let x := Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero
  let g := ∏ i, RatFunc.polyUnit (X - C (↑(t i ^ (-a i)) : K)) (X_sub_C_ne_zero _) ^ m i
  have hg (P : Place K (RatFunc K)) : P.ord (g : RatFunc K) =
      ∑ i, m i * P.ord (RatFunc.X - RatFunc.C (↑(t i ^ (-a i)) : K)) := by
    unfold g
    rw [Units.coe_prod, P.ord_prod _ (fun i _ ↦ Units.ne_zero _)]
    simp only [Place.ord_polyUnit_X_sub_C_zpow]
  have ho (P : Place K (RatFunc K)) :
      P.ord (↑(f / (x ^ e * g)) : RatFunc K) = 0 ↔
        P.ord (f : RatFunc K) = e * P.ord RatFunc.X + P.ord (g : RatFunc K) := by
    rw [Units.val_div_eq_div_val, P.ord_div (Units.ne_zero _) (Units.ne_zero _),
      Units.val_mul, P.ord_mul (Units.ne_zero _) (Units.ne_zero _), Units.val_zpow_eq_zpow_val,
      Place.ord_zpow, show (x : RatFunc K) = RatFunc.X from rfl, sub_eq_zero]
  have hfin' (P : Place K (RatFunc K)) (hP : P ≠ Place.infty K) :
      P.ord (↑(f / (x ^ e * g)) : RatFunc K) = 0 := by
    rw [ho, hg]
    by_cases hP₀ : P = Place.adicOfIrreducible irreducible_X
    · subst P
      simp only [h₀, Place.ord_adicOfIrreducible_X_self, mul_one,
        Place.ord_adicOfIrreducible_X_X_sub_C, mul_zero, sum_const_zero, add_zero, e]
    · rw [Place.ord_X_eq_zero_of_ne hP₀ hP, mul_zero, zero_add]
      exact hfin P hP₀ hP
  -- The product formula rules out a divisor supported only at infinity.
  have h (P : Place K (RatFunc K)) : P.ord (↑(f / (x ^ e * g)) : RatFunc K) = 0 := by
    by_cases hP : P = Place.infty K
    · subst P
      exact Place.ord_eq_zero_of_forall_ne_ord_eq_zero (IsFunctionField.ratFunc K) hfin'
    exact hfin' P hP
  constructor
  · have hinfty := (ho (Place.infty K)).mp (h _)
    have hX : (Place.infty K).ord RatFunc.X = -1 := by
      simp
    rw [hinf, hX, hg] at hinfty
    simp only [Place.ord_infty_X_sub_C, mul_neg_one, sum_neg_distrib, e, m] at hinfty
    have hsum : ∑ i, a i * w i = (∑ i, if 0 < b i then a i * w i else 0) +
        (∑ i, if b i = 0 then a i * w i else 0) + ∑ i, if b i < 0 then a i * w i else 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by split_ifs <;> omega
    omega
  · rw [← Divisor.principal_prod_polyUnit_X_sub_C_zpow univ
      (fun i ↦ (t i ^ (-a i)).val) m, ← Divisor.principal_zpow, ← Divisor.principal_mul]
    refine WeilDivisor.ext fun P ↦ ?_
    rw [Divisor.coeff_principal, Divisor.coeff_principal, ← sub_eq_zero,
      ← Place.ord_div P (Units.ne_zero _) (Units.ne_zero _), ← Units.val_div_eq_div_val]
    exact h P

end QPainleve.ToricQConnection
