/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.HahnSeries.Map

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

end LaurentPolynomial
