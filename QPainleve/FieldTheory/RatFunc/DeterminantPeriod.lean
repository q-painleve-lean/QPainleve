/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.RatFunc.Gauge
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Determinant periods of toric q-connections

The scalar determinant of the Frobenius matrix has a prescribed signed divisor on
the punctured line. At each end its leading coefficient is the product of the
determinants of the cyclic blocks. The determinant gauge at infinity contributes
the degree of the vector bundle. Comparing the leading coefficients eliminates
the affine trivialization and gives the period constraint of §3.1.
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
namespace QPainleve.ToricQConnection

private theorem factor (a b w : ℤ) (t : Kˣ) (ha : b = 0 → a = 1 ∨ a = -1) :
    (if b < 0 then ((-1 : Kˣ) ^ (-b - 1) * t⁻¹) ^ w else 1) /
      (if 0 < b then ((-1 : Kˣ) ^ (b - 1) * t) ^ w else 1) /
      (if b = 0 then (-(t ^ (-a))⁻¹) ^ (a * w) else 1) =
      (-1 / t) ^ w * (-1 : Kˣ) ^ (b * w) := by
  have hp (s : ℤ) : (-1 : Kˣ) ^ (-s) = (-1 : Kˣ) ^ s := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [zpow_mul, zpow_mul, ← mul_zpow]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [ite_eq_left hb, ite_eq_right (not_lt.mpr hb.le),
      ite_eq_right hb.ne, div_one, div_one, zpow_sub,
      hp, div_eq_mul_inv]
    simp [mul_comm]
  · subst b
    rcases ha rfl with rfl | rfl <;> simp [div_eq_mul_inv, mul_comm, zpow_neg, ← inv_zpow]
  · rw [ite_eq_right (not_lt.mpr hb.le), ite_eq_left hb,
      ite_eq_right hb.ne', div_one, one_div, ← inv_zpow,
      ← hp (b - 1), neg_sub, zpow_sub]
    simp [div_eq_mul_inv, mul_comm]

/-- The two cyclic endpoint factors and the signed finite factors combine to the
period of a balanced configuration. -/
theorem period_eq_endpoint_ratio [Fintype ι] (a b w : ι → ℤ) (t : ι → Kˣ)
    (ha : ∀ i, b i = 0 → a i = 1 ∨ a i = -1) (hb : ∑ i, b i * w i = 0) :
    (∏ i, (-1 / t i) ^ w i) =
      (∏ i, if b i < 0 then ((-1 : Kˣ) ^ (-b i - 1) * (t i)⁻¹) ^ w i else 1) /
      (∏ i, if 0 < b i then ((-1 : Kˣ) ^ (b i - 1) * t i) ^ w i else 1) /
      (∏ i, if b i = 0 then (-((t i) ^ (-a i))⁻¹) ^ (a i * w i) else 1) := by
  rw [← prod_div_distrib, ← prod_div_distrib]
  have hs : ∏ i, (-1 : Kˣ) ^ (b i * w i) = 1 := by
    rw [prod_zpow_eq_zpow_sum, hb, zpow_zero]
  rw [← mul_one (∏ i, (-1 / t i) ^ w i)]
  conv_lhs => rhs; rw [← hs]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ (factor _ _ _ _ (ha i)).symm

variable {n : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Comparison of the determinant of the affine Frobenius with the determinants of
the two cyclic endpoint models. A transition of determinant degree `-d` from the
affine frame into the infinity frame gives period `q ^ d`. -/
theorem determinant_period (q : Kˣ) (a b w : ι → ℤ) (t : ι → Kˣ)
    (ha : ∀ i, b i = 0 → a i = 1 ∨ a i = -1) (hb : ∑ i, b i * w i = 0)
    (A G : Matrix n n (RatFunc K)) (hG : G.det ≠ 0)
    (f : (RatFunc K)ˣ) (hA : (f : RatFunc K) = A.det⁻¹) (e : ℤ)
    (hf : Divisor.principal (IsFunctionField.ratFunc K) f =
      e • Divisor.principal (IsFunctionField.ratFunc K)
        (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) +
      ((∑ i, (if b i = 0 then a i * w i else 0) • WeilDivisor.ofPoint (Place.adicOfIrreducible
        (irreducible_X_sub_C (↑(t i ^ (-a i)) : K)))) -
        (∑ i, if b i = 0 then a i * w i else 0) • WeilDivisor.ofPoint (Place.infty K)))
    (h₀ : RatFunc.leadingCoeffAtZero (A.det⁻¹) =
      ↑(∏ i, if 0 < b i then ((-1 : Kˣ) ^ (b i - 1) * t i) ^ w i else 1))
    (hinf : RatFunc.leadingCoeffHom
      (((TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det⁻¹) =
      ↑(∏ i, if b i < 0 then ((-1 : Kˣ) ^ (-b i - 1) * (t i)⁻¹) ^ w i else 1)) :
    q ^ (-G.det.intDegree) = ∏ i, (-1 / t i) ^ w i ∧
      (¬IsOfFinOrder q → q = ∏ i, (-1 / t i) ^ w i → -G.det.intDegree = 1) := by
  suffices he : q ^ (-G.det.intDegree) = ∏ i, (-1 / t i) ^ w i by
    refine ⟨he, fun hq ht ↦ (injective_zpow_iff_not_isOfFinOrder.mpr hq) ?_⟩
    simpa only [zpow_one] using he.trans ht.symm
  have hr := RatFunc.leadingCoeffHom_div_leadingCoeffAtZero_of_principal univ
    (fun i ↦ t i ^ (-a i)) (fun i ↦ if b i = 0 then a i * w i else 0) e f hf
  rw [hA] at hr
  rw [map_inv₀, Matrix.leadingCoeffHom_det_mapMatrix_rescale_mul_mul_nonsing_inv q A G hG,
    mul_inv, ← map_inv₀, ← Units.val_inv_eq_inv_val, ← zpow_neg] at hinf
  rw [period_eq_endpoint_ratio a b w t ha hb]
  apply Units.ext
  rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← hinf, ← h₀, mul_div_assoc, hr]
  rw [eq_div_iff (Units.ne_zero _)]
  congr 1
  simp [Units.coe_prod, apply_ite]
end QPainleve.ToricQConnection
