/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import QPainleve.RingTheory.Ideal.Order.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv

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
  let l : A ≃ₗ[ℤ] MvPolynomial ι B := e.toAddEquiv.toIntLinearEquiv
  let d : Derivation ℤ A A := Derivation.mk'
    (l.symm.toLinearMap ∘ₗ ((pderiv i).toLinearMap.restrictScalars ℤ) ∘ₗ l.toLinearMap)
    (fun x y ↦ by
      change e.symm (pderiv i (e (x * y))) =
        x * e.symm (pderiv i (e y)) + y * e.symm (pderiv i (e x))
      simp)
  apply d.orderAt_span_singleton_le_one
  change e.symm (pderiv i (e a)) ∉ p.asIdeal
  simpa only [ha, pderiv_X_self, map_one] using p.isPrime.one_notMem

end MvPolynomial
