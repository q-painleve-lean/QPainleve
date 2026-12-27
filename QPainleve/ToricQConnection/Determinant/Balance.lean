/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.FieldTheory.RatFunc.Divisor

/-!
# Determinant balance from local orders

The order of the reciprocal determinant at each endpoint is the sum of the signed
exponents of the corresponding blocks. At a finite nonzero place the signed
multiplicities add, even when centres coincide. On the projective line the
finite orders already determine the principal divisor. Its order at infinity
then forces the second coordinate balance `∑ i, a i * w i = 0` in §3.3.
The rank balance `∑ i, b i * w i = 0` is a separate hypothesis of `determinant_period`.
-/

public section

open scoped RatFunc Polynomial
open TauCeti TauCeti.AlgebraicGeometry Polynomial Finset

namespace QPainleve.ToricQConnection

variable {K ι : Type*} [Field K] [Fintype ι]

variable (a b w : ι → ℤ) (t : ι → Kˣ) (f : (RatFunc K)ˣ)
    (h₀ : (Place.adicOfIrreducible (irreducible_X (R := K))).ord (f : RatFunc K) =
      ∑ i, if 0 < b i then a i * w i else 0)
    (hfin : ∀ P : Place K (RatFunc K), P ≠ Place.adicOfIrreducible irreducible_X →
      P ≠ Place.infty K → P.ord (f : RatFunc K) =
        ∑ i, (if b i = 0 then a i * w i else 0) *
          P.ord (RatFunc.X - RatFunc.C (↑(t i ^ (-a i)) : K)))

include h₀ hfin

private theorem finite_determinant_orders (P : Place K (RatFunc K)) (hP : P ≠ Place.infty K) :
    P.ord (f : RatFunc K) = (∑ i, if 0 < b i then a i * w i else 0) * P.ord RatFunc.X +
      ∑ i, (if b i = 0 then a i * w i else 0) *
        P.ord (RatFunc.X - RatFunc.C (↑(t i ^ (-a i)) : K)) := by
  by_cases hP₀ : P = Place.adicOfIrreducible irreducible_X
  · subst P
    simp only [h₀, Place.ord_adicOfIrreducible_X_self, mul_one,
      Place.ord_adicOfIrreducible_X_X_sub_C, mul_zero, sum_const_zero, add_zero]
  · rw [Place.ord_X_eq_zero_of_ne hP₀ hP, mul_zero, zero_add]
    exact hfin P hP₀ hP

/-- The order at zero and the orders on the punctured line suffice for the
principal divisor input of `determinant_period`. -/
theorem determinant_principal_of_orders :
    Divisor.principal (IsFunctionField.ratFunc K) f =
      (∑ i, if 0 < b i then a i * w i else 0) • Divisor.principal (IsFunctionField.ratFunc K)
        (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) +
      ((∑ i, (if b i = 0 then a i * w i else 0) • WeilDivisor.ofPoint (Place.adicOfIrreducible
        (irreducible_X_sub_C (↑(t i ^ (-a i)) : K)))) -
        (∑ i, if b i = 0 then a i * w i else 0) • WeilDivisor.ofPoint (Place.infty K)) := by
  exact (RatFunc.principal_of_finite_orders univ (fun i ↦ (t i ^ (-a i)).val)
    (fun i ↦ if b i = 0 then a i * w i else 0) _ f
    (finite_determinant_orders a b w t f h₀ hfin)).1

/-- The orders of the reciprocal determinant at both endpoints and on the
punctured line imply the determinant balance `∑ i, a i * w i = 0`. The rank
balance `∑ i, b i * w i = 0` is independent of this order computation. -/
theorem determinant_balance_of_orders
    (hinf : (Place.infty K).ord (f : RatFunc K) = ∑ i, if b i < 0 then a i * w i else 0) :
    ∑ i, a i * w i = 0 := by
  have hh := (RatFunc.principal_of_finite_orders univ (fun i ↦ (t i ^ (-a i)).val)
    (fun i ↦ if b i = 0 then a i * w i else 0) _ f
    (finite_determinant_orders a b w t f h₀ hfin)).2
  rw [hinf] at hh
  have hsum : ∑ i, a i * w i = (∑ i, if 0 < b i then a i * w i else 0) +
      (∑ i, if b i = 0 then a i * w i else 0) + ∑ i, if b i < 0 then a i * w i else 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by split_ifs <;> omega
  omega

end QPainleve.ToricQConnection
