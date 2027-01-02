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

/-- Reciprocal multipliers induce mutually inverse rescalings of power series. -/
theorem ringHomInvPair_rescale {R : Type*} [CommSemiring R] {a b : R} (h : a * b = 1) :
    RingHomInvPair (rescale a) (rescale b) :=
  ⟨by rw [← rescale_mul, h, rescale_one],
    by rw [← rescale_mul, mul_comm, h, rescale_one]⟩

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

/-- Two substitutions by reciprocal multiples of the variable cancel. -/
theorem rescale_comp_eq_id (a b : R) (h : a * b = 1) :
    (σ(b)).comp σ(a) = RingHom.id R[X] := by
  apply Polynomial.ringHom_ext
  · intro c
    change aeval (C b * X) (aeval (C a * X) (C c)) = C c
    simp
  · change aeval (C b * X) (aeval (C a * X) X) = X
    rw [aeval_X, map_mul, aeval_C, aeval_X, ← mul_assoc, algebraMap_eq, ← map_mul, h,
      map_one, one_mul]

/-- Reciprocal substitutions give inverse scalar maps for semilinear extension. -/
theorem ringHomInvPair_rescale {a b : R} (h : a * b = 1) :
    RingHomInvPair σ(a) σ(b) :=
  ⟨rescale_comp_eq_id a b h, rescale_comp_eq_id b a ((mul_comm b a).trans h)⟩

end Polynomial
