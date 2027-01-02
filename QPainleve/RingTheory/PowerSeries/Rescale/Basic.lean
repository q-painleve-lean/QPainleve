/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Rescaling power series and their polynomial truncations -/

public section

open scoped PowerSeries
open Polynomial

namespace PowerSeries

/-- Truncating a rescaled series amounts to polynomial substitution. -/
theorem trunc_rescale {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (p : R⟦X⟧) :
    trunc n (rescale q p) = (trunc n p).comp (Polynomial.C q * Polynomial.X) := by
  ext i
  rw [coeff_trunc, coeff_rescale, comp_C_mul_X_coeff, coeff_trunc]
  split <;> simp [mul_comm]

/-- Rescaling restricts to substitution on polynomials. -/
theorem rescale_algebraMap_polynomial {R : Type*} [CommSemiring R] (q : R) (p : R[X]) :
    rescale q (algebraMap R[X] R⟦X⟧ p) = algebraMap R[X] R⟦X⟧
      ((aeval (R := R) (Polynomial.C q * Polynomial.X)).toRingHom p) := by
  change rescale q (p : R⟦X⟧) = (aeval (R := R) (Polynomial.C q * Polynomial.X) p : R[X])
  rw [← comp_eq_aeval]
  ext i
  rw [coeff_rescale, coeff_coe, coeff_coe, comp_C_mul_X_coeff, mul_comm]

end PowerSeries

namespace Polynomial

variable {R : Type*} [CommSemiring R]

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "σ(" q ")" => AlgHom.toRingHom (aeval (R := R) (C q * X))

/-- The substitution preserves the ideal of the origin even for a nonunit multiplier. -/
theorem map_span_X_le_of_rescale (q : R) : (I).map σ(q) ≤ I := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  change aeval (C q * X) X ∈ I
  rw [aeval_X]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end Polynomial
