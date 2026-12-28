/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Basic
public import Mathlib.RingTheory.Norm.Basic
import QPainleve.RingTheory.Polynomial.Resultant.Cubic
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

namespace QPainleve.ToricQConnection.Cubic.Equation

variable {R : Type*} [CommRing R] (P : Equation R)

/-- The spectral polynomial is monic in the second variable. -/
theorem monic_polynomial : P.polynomial.Monic := by
  nontriviality R
  rw [polynomial_def, Monic.def]
  simpa only [map_one, one_mul] using
    (leadingCoeff_cubic (b := ((degreeLTEquiv R 2).symm P.a).val)
      (c := ((degreeLTEquiv R 3).symm P.b).val)
      (d := ((degreeLTEquiv R 4).symm P.c).val) (one_ne_zero (α := R[X])))

@[simp] theorem natDegree_polynomial [Nontrivial R] : P.polynomial.natDegree = 3 := by
  rw [polynomial_def]
  simpa only [map_one, one_mul] using
    (natDegree_cubic (b := ((degreeLTEquiv R 2).symm P.a).val)
      (c := ((degreeLTEquiv R 3).symm P.b).val)
      (d := ((degreeLTEquiv R 4).symm P.c).val) (one_ne_zero (α := R[X])))

/-- The homogenized expression is the actual algebra norm of multiplication
by `η₀ + X Z` in the quotient by the cubic. -/
theorem algebra_norm (k : R) :
    Algebra.norm R[X] (AdjoinRoot.mk P.polynomial (C X * X + C (offset k))) = P.norm k := by
  nontriviality R
  rw [AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le P.monic_polynomial
      (n := 1) natDegree_linear_le, natDegree_polynomial, polynomial_def, norm_def]
  have he := resultant_cubic_linear (1 : R[X]) ((degreeLTEquiv R 2).symm P.a).val
      ((degreeLTEquiv R 3).symm P.b).val ((degreeLTEquiv R 4).symm P.c).val X (offset k)
  rw [map_one, one_mul, one_mul] at he
  rw [he]
  ring

end QPainleve.ToricQConnection.Cubic.Equation
