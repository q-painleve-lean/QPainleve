/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Basic
public import QPainleve.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# The norm on the cubic quotient

The quotient is defined by the monic polynomial itself and need not be
a field. The algebra norm agrees with the homogenized evaluation, so the
coefficient computation also applies to singular or nonreduced cubics.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic.Equation

variable {R : Type*} [CommRing R] (P : Equation R)

/-- The homogenized expression is the actual algebra norm of multiplication
by `η₀ + X Z` in the quotient by the cubic. -/
theorem algebra_norm (k : R) :
    Algebra.norm R[X] (AdjoinRoot.mk P.polynomial (C X * X + C (offset k))) = P.norm k := by
  nontriviality R
  rw [AdjoinRoot.norm_mk_C_mul_X_add_C P.monic_polynomial, natDegree_polynomial, norm_def]
  simp [Finset.sum_range_succ, polynomial_eq_toPoly]
  ring

end QPainleve.ToricQConnection.Cubic.Equation
