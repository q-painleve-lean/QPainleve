/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc

/-!
# Principal divisors from orders on the affine line

Compare a rational function with a product of signed powers of linear
factors. The product formula determines the missing order at infinity.
The centres in the product can repeat, and can include zero.
-/

public section

open scoped RatFunc Polynomial
open TauCeti TauCeti.AlgebraicGeometry Polynomial Finset

namespace RatFunc

/-- Finite orders given by a signed product of linear factors determine the
principal divisor on the projective line and the missing order at infinity.
The power of the coordinate is kept separate even if some centres are zero. -/
theorem principal_of_finite_orders {K ι : Type*} [Field K]
    (s : Finset ι) (c : ι → K) (m : ι → ℤ) (e : ℤ) (f : (RatFunc K)ˣ)
    (hfin : ∀ P : Place K (RatFunc K), P ≠ Place.infty K →
      P.ord (f : RatFunc K) = e * P.ord RatFunc.X +
        ∑ i ∈ s, m i * P.ord (RatFunc.X - RatFunc.C (c i))) :
    Divisor.principal (IsFunctionField.ratFunc K) f =
      e • Divisor.principal (IsFunctionField.ratFunc K)
        (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) +
      ((∑ i ∈ s, m i • WeilDivisor.ofPoint (Place.adicOfIrreducible
        (irreducible_X_sub_C (c i)))) -
        (∑ i ∈ s, m i) • WeilDivisor.ofPoint (Place.infty K)) ∧
    (Place.infty K).ord (f : RatFunc K) = -(e + ∑ i ∈ s, m i) := by
  let x := Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero
  let g := ∏ i ∈ s, RatFunc.polyUnit (Polynomial.X - Polynomial.C (c i)) (X_sub_C_ne_zero _) ^ m i
  have hg (P : Place K (RatFunc K)) : P.ord (g : RatFunc K) =
      ∑ i ∈ s, m i * P.ord (RatFunc.X - RatFunc.C (c i)) := by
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
    exact hfin P hP
  -- The product formula rules out a divisor supported only at infinity.
  have h (P : Place K (RatFunc K)) : P.ord (↑(f / (x ^ e * g)) : RatFunc K) = 0 := by
    by_cases hP : P = Place.infty K
    · subst P
      exact Place.ord_eq_zero_of_forall_ne_ord_eq_zero (IsFunctionField.ratFunc K) hfin'
    exact hfin' P hP
  constructor
  · rw [← Divisor.principal_prod_polyUnit_X_sub_C_zpow s c m, ← Divisor.principal_zpow,
      ← Divisor.principal_mul]
    refine WeilDivisor.ext fun P ↦ ?_
    rw [Divisor.coeff_principal, Divisor.coeff_principal, ← sub_eq_zero,
      ← Place.ord_div P (Units.ne_zero _) (Units.ne_zero _), ← Units.val_div_eq_div_val]
    exact h P
  · have hinfty := (ho (Place.infty K)).mp (h _)
    have hX : (Place.infty K).ord RatFunc.X = -1 := by simp
    rw [hX, hg] at hinfty
    simpa only [Place.ord_infty_X_sub_C, mul_neg_one, sum_neg_distrib, neg_add] using hinfty

end RatFunc
