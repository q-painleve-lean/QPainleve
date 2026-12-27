/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.FieldTheory.RatFunc.LeadingCoeff
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Leading coefficients of signed divisors on the punctured line

Compare the two normalized endpoint coefficients of a rational function using its
principal divisor. Centres may repeat and the multiplicities may be negative.
-/

public section

open scoped LaurentSeries Polynomial RatFunc
open TauCeti TauCeti.AlgebraicGeometry Polynomial Finset

variable {K ι : Type*} [Field K]

namespace RatFunc

@[simp] theorem leadingCoeffAtZero_X_sub_C (t : K) (ht : t ≠ 0) :
    leadingCoeffAtZero (X - C t) = -t := by
  rw [leadingCoeffAtZero_apply, map_sub, sub_eq_add_neg, HahnSeries.leadingCoeff_add_eq_right]
  · simp [HahnSeries.C_apply, HahnSeries.leadingCoeff_neg]
  · simp [HahnSeries.C_apply, ht]

/-- Comparison of the leading coefficients at the two ends of the punctured line.
The order at zero is arbitrary and the nonzero centres can occur with signed multiplicities. -/
theorem leadingCoeffHom_div_leadingCoeffAtZero_of_principal
    (s : Finset ι) (t : ι → Kˣ) (x : ι → ℤ) (e : ℤ)
    (f : (RatFunc K)ˣ)
    (hf : Divisor.principal (IsFunctionField.ratFunc K) f =
      e • Divisor.principal (IsFunctionField.ratFunc K)
        (Units.mk0 (X : RatFunc K) X_ne_zero) +
      ((∑ i ∈ s, x i • WeilDivisor.ofPoint (Place.adicOfIrreducible
        (irreducible_X_sub_C (t i).val))) -
        (∑ i ∈ s, x i) • WeilDivisor.ofPoint (Place.infty K))) :
    leadingCoeffHom (f : RatFunc K) / leadingCoeffAtZero (f : RatFunc K) =
      ∏ i ∈ s, (-(t i).val⁻¹) ^ x i := by
  rw [← Divisor.principal_prod_polyUnit_X_sub_C_zpow s (fun i ↦ (t i).val) x,
    ← Divisor.principal_zpow, ← Divisor.principal_mul] at hf
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq
    (IsFunctionField.ratFunc K) isIntegrallyClosedIn_ratFunc hf
  rw [hc, algebraMap_eq_C]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.coe_prod,
    TauCeti.RatFunc.coe_polyUnit, map_mul, map_prod, map_zpow₀, leadingCoeffHom_X,
    leadingCoeffAtZero_X, leadingCoeffHom_C, leadingCoeffAtZero_C, one_zpow, one_mul]
  rw [mul_div_mul_left _ _ c.ne_zero, ← prod_div_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [leadingCoeffHom_algebraMap, leadingCoeff_X_sub_C, map_sub, algebraMap_X, algebraMap_C,
    leadingCoeffAtZero_X_sub_C _ (t i).ne_zero, one_zpow, one_div, ← inv_zpow, inv_neg]

end RatFunc
