/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Cyclic.Gauge
public import QPainleve.RingTheory.LaurentSeries.ScalarGauge
import QPainleve.Algebra.Ring.Units

/-! # The change of local type under elementary mutation -/

public section

open HahnSeries PowerSeries TauCeti.LaurentSeries QPainleve.LaurentSeries
open scoped LaurentSeries PowerSeries

namespace QPainleve.ToricQConnection

variable {R : Type*} [CommRing R] {q : Rˣ}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

include hq

/-- At infinity the ratio p/X vanishes and the whole modification is
removed by a scalar gauge reducing to the identity. -/
theorem exists_mutationGauge_infty {M : Type*} [MulAction R⸨X⸩ M]
    (p : R) {D D' : M} (hD : (1 - single 1 p : R⸨X⸩) • D' = D) :
    ∃ x : R⟦X⟧ˣ, constantCoeff x.val = 1 ∧
      TauCeti.LaurentSeries.rescale q⁻¹ x.val • D' = (x.val : R⸨X⸩) • D := by
  have hi (n : ℕ) (hn : 0 < n) : IsUnit ((↑q⁻¹ : R) ^ n - 1) := by
    simpa only [neg_sub, zpow_neg, zpow_natCast, zpow_zero, Units.val_one,
      ← inv_pow, Units.val_pow_eq_pow_val] using
      (Units.isUnit_zpow_sub_zpow_of_lt hq 0 (-n) (by omega)).neg
  let a := 1 - PowerSeries.C p * X
  have ha : constantCoeff a = 1 := by simp [a]
  refine ⟨dilationGauge hi ha, constantCoeff_dilationGauge .., ?_⟩
  have he : (1 - single 1 p : R⸨X⸩) * 1 = a := by
    simp [a, HahnSeries.C_apply, single_mul_single]
  simpa only [one_smul] using rescale_dilationGauge_smul (q := q⁻¹) hi ha he hD

/-- At zero the residual monomial is −X/p. The exponent increases by
the rank and the product of the arrows acquires the factor (−1/p)ᵐ. -/
theorem exists_mutationGauge_zero {m : ℕ} [NeZero m] (p : Rˣ) (a : ℤ)
    (u : ZMod m → Rˣ) (D' : Matrix (ZMod m) (ZMod m) R⸨X⸩)
    (hD : (1 - single (-1) (p : R) : R⸨X⸩) • D' = cyclicMonomialMatrix a u) :
    ∃ (x : R⟦X⟧ˣ) (v : ZMod m → Rˣ), constantCoeff x.val = 1 ∧
      (∏ j, v j) = (-p⁻¹) ^ m * ∏ j, u j ∧
      TauCeti.LaurentSeries.rescale q x.val • D' =
        (x.val : R⸨X⸩) • cyclicMonomialMatrix (a + m) v := by
  let b := 1 - PowerSeries.C (↑p⁻¹ : R) * X
  have hb : constantCoeff b = 1 := by simp [b]
  have he : (1 - single (-1) (p : R) : R⸨X⸩) * (single 1 (↑(-p⁻¹) : R) : R⸨X⸩) = (b : R⸨X⸩) := by
    simp [b, sub_mul, HahnSeries.C_apply, single_mul_single]
  refine ⟨dilationGauge hq hb, fun j ↦ -p⁻¹ * u j, constantCoeff_dilationGauge .., ?_, ?_⟩
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
  · simpa only [single_smul_cyclicMonomialMatrix, one_mul] using
      rescale_dilationGauge_smul (q := q) hq hb he hD

end QPainleve.ToricQConnection
