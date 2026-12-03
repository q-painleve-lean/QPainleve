/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import QPainleve.RingTheory.Ideal.Order.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Basic

/-!
# Local order of a polynomial coordinate

At a prime containing a polynomial coordinate, differentiation in that coordinate
detects its linear term after clearing localization denominators.
-/

public section

namespace MvPolynomial

/-- A polynomial coordinate of a ring has order at most one at every prime, over any
coefficient ring. An element outside the prime cannot multiply the coordinate into the
square of the prime, since the partial derivative of that product recovers the element
modulo the prime. -/
theorem orderAt_span_singleton_le_one_of_coordinate {A B ι : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* _root_.MvPolynomial ι B) (a : A) (i : ι) (ha : e a = X i) (p : PrimeSpectrum A) :
    (Ideal.span {a}).orderAt p ≤ 1 := by
  let d := ((pderiv i).restrictScalars ℤ).conjAlgEquiv e.toIntAlgEquiv.symm
  apply d.orderAt_span_singleton_le_one
  simpa [d, ha] using p.isPrime.one_notMem

end MvPolynomial
