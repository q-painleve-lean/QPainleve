/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Cyclic.Gauge
import QPainleve.Data.ZMod.IntCast

/-! # Degree coefficients in a cyclic Laurent block -/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.LaurentSeries

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
local notation "V" => (ZMod m → R⸨X⸩)

omit [NeZero m] in
/-- Coefficient at degree s in the cyclic residue basis. -/
def degreeCoeff (R : Type*) [CommSemiring R] (m : ℕ) (s : ℤ) :
    (ZMod m → R⸨X⸩) →ₗ[R] R :=
  (HahnSeries.coeff.linearMap (s / (m : ℤ))).comp (LinearMap.proj (s : ZMod m))

omit [NeZero m] in
theorem degreeCoeff_apply (s : ℤ) (x : V) :
    degreeCoeff R m s x = (x (s : ZMod m)).coeff (s / m) := by rfl

/-- A cyclic monomial matrix shifts the degree by `a`. Rescaling contributes the
corresponding power of the Laurent exponent. -/
theorem degreeCoeff_cyclicMonomialMatrix_mulVec (a : ℤ) (u : ZMod m → Rˣ) (p : Rˣ)
    (s : ℤ) (x : V) :
    degreeCoeff R m (s + a) ((cyclicMonomialMatrix a u).mulVec (rescale p ∘ x)) =
      (↑(u s * p ^ (s / m : ℤ)) : R) * degreeCoeff R m s x := by
  have hd : (s + a) / (m : ℤ) = (a + (s : ZMod m).val) / m + s / m := by
    simpa using (ZMod.ediv_add_val_add_ediv a s (0 : ZMod m)).symm
  rw [degreeCoeff_apply, Int.cast_add, cyclicMonomialMatrix_mulVec_apply_add, coeff_single_mul,
    hd, add_sub_cancel_left, Function.comp_apply, coeff_rescale, Units.val_mul, mul_assoc,
    degreeCoeff_apply]

end QPainleve.LaurentSeries
