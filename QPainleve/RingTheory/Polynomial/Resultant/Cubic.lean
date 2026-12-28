/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.RingTheory.Polynomial.Resultant.PseudoDivision
import Mathlib.Tactic.Ring

/-!
# A cubic and a linear form

Evaluate the resultant by pseudo-division with a regular leading coefficient,
then specialize the leading coefficient. This permits zero divisors and
degree drops in either input.
-/

public noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R]

private theorem resultant_cubic_linear_regular (a b c d u v : R) (hu : IsRegular u) :
    resultant (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) (C u * X + C v) 3 1 =
      a * v ^ 3 - b * u * v ^ 2 + c * u ^ 2 * v - d * u ^ 3 := by
  let Q := C (a * u ^ 2) * X ^ 2 + C (b * u ^ 2 - a * u * v) * X +
    C (c * u ^ 2 - b * u * v + a * v ^ 2)
  have he : C (u ^ 3) * (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) =
      (C u * X + C v) * Q + C (d * u ^ 3 - c * u ^ 2 * v + b * u * v ^ 2 - a * v ^ 3) * 1 := by
    simp only [Q, map_add, map_sub, map_mul, map_pow]
    ring
  have hr := pow_mul_resultant_eq_of_C_mul_eq (m := 3) (n := 1) (k := 0)
    he (Nat.add_le_add_right natDegree_quadratic_le 1) natDegree_linear_le
    (by simp) (by decide)
  simp only [pow_one, mul_one, coeff_add, coeff_mul_X, coeff_C_zero, coeff_C_succ,
    add_zero, tsub_zero, resultant_zero_right_deg, AddMonoidAlgebra.coeff_one_zero] at hr
  apply (hu.pow 3).left
  dsimp only
  rw [hr]
  ring

/-- Homogeneous evaluation for a cubic and a linear form at formal degrees
three and one over any commutative ring. -/
theorem resultant_cubic_linear (a b c d u v : R) :
    resultant (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) (C u * X + C v) 3 1 =
      a * v ^ 3 - b * u * v ^ 2 + c * u ^ 2 * v - d * u ^ 3 := by
  have h := resultant_cubic_linear_regular (C a) (C b) (C c) (C d) X (C v) monic_X.isRegular
  have he := congrArg (evalRingHom u) h
  rw [← resultant_map_map] at he
  repeat' first
    | rw [Polynomial.map_add] at he
    | rw [Polynomial.map_mul] at he
    | rw [Polynomial.map_pow] at he
    | rw [map_X] at he
    | rw [map_C] at he
  rw [coe_evalRingHom] at he
  repeat' first
    | rw [eval_X] at he
    | rw [eval_C] at he
  simpa only [coe_evalRingHom, eval_X, eval_C, eval_sub, eval_add, eval_mul, eval_pow] using! he

end Polynomial
