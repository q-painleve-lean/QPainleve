/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Basic
public import Mathlib.RingTheory.Norm.Basic
import QPainleve.RingTheory.Polynomial.Resultant.Linear
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# The norm on the cubic quotient

The quotient is defined by the monic polynomial itself and need not be
a field. The algebra norm agrees with the homogenized evaluation, so the
coefficient computation also applies to singular or nonreduced cubics.
-/

public noncomputable section

open Polynomial

/-- The norm of an arbitrary linear form on a monic polynomial quotient is
homogeneous evaluation, with no invertibility requirement on its coefficients. -/
theorem AdjoinRoot.norm_mk_C_mul_X_add_C {S : Type*} [CommRing S] {g : S[X]}
    (hg : g.Monic) (u v : S) :
    Algebra.norm S (AdjoinRoot.mk g (C u * X + C v)) =
      ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * (-u) ^ (g.natDegree - i) * v ^ i := by
  rw [AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le hg (n := 1) natDegree_linear_le,
    resultant_C_mul_X_add_C_right]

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
