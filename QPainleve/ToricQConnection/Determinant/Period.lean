/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.FieldTheory.RatFunc.LeadingCoeff
public import TauCeti.FieldTheory.RatFunc.Gauge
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

namespace QPainleve.ToricQConnection

variable {G : Type*} [CommGroup G] [HasDistribNeg G]

private theorem factor (a b w : ℤ) (t : G) (ha : b = 0 → a = 1 ∨ a = -1) :
    (if b < 0 then ((-1 : G) ^ (-b - 1) * t⁻¹) ^ w else 1) /
      (if 0 < b then ((-1 : G) ^ (b - 1) * t) ^ w else 1) /
      (if b = 0 then (-(t ^ (-a))⁻¹) ^ (a * w) else 1) =
      (-1 : G) ^ (b * w) * (-1 / t) ^ w := by
  rw [mul_comm _ ((-1 / t) ^ w)]
  have hp (s : ℤ) : (-1 : G) ^ (-s) = (-1 : G) ^ s := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [zpow_mul, zpow_mul, ← mul_zpow]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · rw [ite_eq_left hb, ite_eq_right (not_lt.mpr hb.le), ite_eq_right hb.ne, div_one, div_one,
      zpow_sub,
      hp, div_eq_mul_inv]
    simp [mul_comm]
  · subst b
    rcases ha rfl with rfl | rfl <;> simp [div_eq_mul_inv, mul_comm, zpow_neg, ← inv_zpow]
  · rw [ite_eq_right (not_lt.mpr hb.le), ite_eq_left hb, ite_eq_right hb.ne', div_one, one_div,
      ← inv_zpow,
      ← hp (b - 1), neg_sub, zpow_sub]
    simp [div_eq_mul_inv, mul_comm]

/-- The two cyclic endpoint factors and the signed finite factors combine to the
period of a balanced configuration. -/
theorem period_eq_endpoint_ratio [Fintype ι] (a b w : ι → ℤ) (t : ι → G)
    (ha : ∀ i, b i = 0 → a i = 1 ∨ a i = -1) (hb : ∑ i, b i * w i = 0) :
    (∏ i, (-1 / t i) ^ w i) =
      (∏ i, if b i < 0 then ((-1 : G) ^ (-b i - 1) * (t i)⁻¹) ^ w i else 1) /
      (∏ i, if 0 < b i then ((-1 : G) ^ (b i - 1) * t i) ^ w i else 1) /
      (∏ i, if b i = 0 then (-((t i) ^ (-a i))⁻¹) ^ (a i * w i) else 1) := by
  rw [← prod_div_distrib, ← prod_div_distrib]
  refine (Finset.prod_zpow_mul_eq_prod_of_sq_eq_one univ (y := (-1 : G)) neg_one_sq
    (e := fun i ↦ b i * w i) ⟨0, by simpa using hb⟩ (fun i ↦ (-1 / t i) ^ w i)).symm.trans ?_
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
