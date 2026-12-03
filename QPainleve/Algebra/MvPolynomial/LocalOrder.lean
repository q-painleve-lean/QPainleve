/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.RingTheory.Ideal.Order
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Ideal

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
  by_contra! h
  have h₂ : (2 : ℕ∞) ≤ (Ideal.span {a}).orderAt p :=
    (ENat.natCast_add_one_le_iff (m := 1)).mpr h
  have haP : a ∈ p.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mp ((Ideal.one_le_orderAt_iff _ _).mp h.le)
  let L := Localization.AtPrime p.asIdeal
  have hloc := (Ideal.natCast_le_orderAt_iff _ p 2).mp h₂
    (Ideal.mem_map_of_mem (algebraMap A L) (Ideal.mem_span_singleton_self a))
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal L, ← Ideal.map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.asIdeal.primeCompl L] at hloc
  obtain ⟨s, hs, hsa⟩ := hloc
  let Q := p.asIdeal.map e
  have hx : X i ∈ Q := ha ▸ Ideal.mem_map_of_mem e haP
  have hsq : e s * X i ∈ Q ^ 2 := by
    simpa only [Q, ← Ideal.map_pow, ← ha, ← map_mul] using Ideal.mem_map_of_mem e hsa
  have hd := (pderiv i).apply_mem_of_mem_sq hsq
  rw [pderiv_mul, pderiv_X_self, mul_one] at hd
  exact hs (Ideal.apply_mem_of_equiv_iff.mp
    ((Q.add_mem_iff_right (Q.mul_mem_left _ hx)).mp hd))

end MvPolynomial
