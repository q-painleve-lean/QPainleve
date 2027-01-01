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
  ext n
  simp only [HahnSeries.coeff_mapRingHom, coeff_toLaurentSeries, AddMonoidAlgebra.coeff_mapRingHom]

end LaurentPolynomial
