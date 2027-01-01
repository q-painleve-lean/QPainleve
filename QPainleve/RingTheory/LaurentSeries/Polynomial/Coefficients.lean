/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

/-! # The Laurent polynomial inclusion commutes with coefficient maps -/

public section

open scoped LaurentSeries

namespace LaurentPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Changing coefficients before or after passage from Laurent polynomials
to Laurent series gives the same expansion. -/
@[simp] theorem mapRingHom_toLaurentSeries (φ : R →+* S) (p : R[T;T⁻¹]) :
    HahnSeries.mapRingHom φ (toLaurentSeries p) =
      toLaurentSeries (AddMonoidAlgebra.mapRingHom ℤ φ p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | single n r =>
    rw [toLaurentSeries_single, HahnSeries.mapRingHom_single,
      AddMonoidAlgebra.mapRingHom_single, toLaurentSeries_single]

/-- The Laurent polynomial inclusion is natural in the coefficient semiring. -/
theorem mapRingHom_algebraMap (φ : R →+* S) (p : R[T;T⁻¹]) :
    HahnSeries.mapRingHom φ (algebraMap R[T;T⁻¹] R⸨X⸩ p) =
      algebraMap S[T;T⁻¹] S⸨X⸩ (AddMonoidAlgebra.mapRingHom ℤ φ p) := by
  rw [algebraMap_eq_toLaurentSeries, algebraMap_eq_toLaurentSeries, mapRingHom_toLaurentSeries]

end LaurentPolynomial
