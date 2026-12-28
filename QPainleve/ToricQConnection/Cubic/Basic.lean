/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.Ring

/-!
# Monic cubic spectral equations and their norms

An equation has the form `Z³ + a(X) Z² + b(X) Z + c(X)` with
degrees at most one, two and three respectively. We store coefficient
vectors using the usual increasing order. The norm is the homogenized
evaluation at `(-η₀, X)` with the sign appropriate to odd degree.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic

/-- Coefficients of a monic cubic of total degree three. -/
@[ext] structure Equation (R : Type*) where
  /-- Coefficients of the linear polynomial multiplying the square. -/
  a : Fin 2 → R
  /-- Coefficients of the quadratic multiplying the first power. -/
  b : Fin 3 → R
  /-- Coefficients of the constant term in the second variable. -/
  c : Fin 4 → R

variable {R : Type*} [CommRing R]

/-- The constant part of the shifted spectral coordinate. -/
def offset (k : R) : R[X] := 1 + C k * X ^ 3

theorem offset_def (k : R) : offset k = 1 + C k * X ^ 3 := by rfl

@[simp] theorem eval_offset (k x : R) : (offset k).eval x = 1 + k * x ^ 3 := by
  simp [offset_def]

namespace Equation

variable (P : Equation R) (k x z : R)

/-- The polynomial in the second variable. -/
def polynomial : R[X][X] :=
  X ^ 3 + C ((degreeLTEquiv R 2).symm P.a).val * X ^ 2 +
    C ((degreeLTEquiv R 3).symm P.b).val * X + C ((degreeLTEquiv R 4).symm P.c).val

/-- Evaluation of the cubic at a pair of scalars. -/
def value : R := P.polynomial.evalEval x z

/-- Norm of multiplication by `η₀ + X Z` on the monic cubic. -/
def norm : R[X] :=
  offset k ^ 3 - X * ((degreeLTEquiv R 2).symm P.a).val * offset k ^ 2 +
    X ^ 2 * ((degreeLTEquiv R 3).symm P.b).val * offset k -
    X ^ 3 * ((degreeLTEquiv R 4).symm P.c).val

/-- Expand the norm. -/
theorem norm_def : P.norm k =
  offset k ^ 3 - X * ((degreeLTEquiv R 2).symm P.a).val * offset k ^ 2 +
    X ^ 2 * ((degreeLTEquiv R 3).symm P.b).val * offset k -
    X ^ 3 * ((degreeLTEquiv R 4).symm P.c).val := by rfl

/-- Expand the polynomial. -/
theorem polynomial_def : P.polynomial =
  X ^ 3 + C ((degreeLTEquiv R 2).symm P.a).val * X ^ 2 +
    C ((degreeLTEquiv R 3).symm P.b).val * X + C ((degreeLTEquiv R 4).symm P.c).val := by rfl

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

@[simp] theorem coeff_zero_polynomial :
    P.polynomial.coeff 0 = ((degreeLTEquiv R 4).symm P.c).val := by
  simp [polynomial_def, coeff_X_pow]

@[simp] theorem coeff_one_polynomial :
    P.polynomial.coeff 1 = ((degreeLTEquiv R 3).symm P.b).val := by
  simp [polynomial_def, coeff_X_pow]

@[simp] theorem coeff_two_polynomial :
    P.polynomial.coeff 2 = ((degreeLTEquiv R 2).symm P.a).val := by
  simp [polynomial_def, coeff_X_pow]

@[simp] theorem coeff_three_polynomial :
    P.polynomial.coeff 3 = 1 := by
  simp [polynomial_def, coeff_X_pow]

/-- The spectral equation can be recovered from its polynomial. -/
theorem polynomial_injective : Function.Injective (polynomial (R := R)) := by
  intro P Q h
  have hc := congrArg (fun p : R[X][X] ↦ p.coeff 0) h
  have hb := congrArg (fun p : R[X][X] ↦ p.coeff 1) h
  have ha := congrArg (fun p : R[X][X] ↦ p.coeff 2) h
  simp only [coeff_zero_polynomial, coeff_one_polynomial, coeff_two_polynomial] at ha hb hc
  exact Equation.ext ((degreeLTEquiv R 2).symm.injective (Subtype.ext ha))
    ((degreeLTEquiv R 3).symm.injective (Subtype.ext hb))
    ((degreeLTEquiv R 4).symm.injective (Subtype.ext hc))

/-- The evaluation is the iterated evaluation of the two-variable equation. -/
theorem value_def : P.value x z = P.polynomial.evalEval x z := by rfl

/-- Evaluate via the nine scalar coefficients. -/
theorem value_eq :
    P.value x z = z ^ 3 + (P.a 0 + P.a 1 * x) * z ^ 2 +
      (P.b 0 + P.b 1 * x + P.b 2 * x ^ 2) * z +
      (P.c 0 + P.c 1 * x + P.c 2 * x ^ 2 + P.c 3 * x ^ 3) := by
  simp [value_def, evalEval, polynomial_def, degreeLTEquiv, Fin.sum_univ_succ]
  ring

/-- At a zero of the linear form, the norm evaluates to the cleared cubic value. -/
theorem eval_norm_of_mul_add_eq_zero (h : x * z + (offset k).eval x = 0) :
    (P.norm k).eval x = -(x ^ 3) * P.value x z := by
  have he := eq_neg_of_add_eq_zero_right h
  rw [norm_def, value_def, polynomial_def]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, evalEval, eval_add, eval_C, he]
  ring

/-- Coefficients of the norm in increasing order. -/
def normCoeffs : Fin 10 → R :=
  ![1, -P.a 0, P.b 0 - P.a 1, 3 * k + P.b 1 - P.c 0,
    P.b 2 - 2 * k * P.a 0 - P.c 1, k * P.b 0 - 2 * k * P.a 1 - P.c 2,
    3 * k ^ 2 + k * P.b 1 - P.c 3, k * P.b 2 - k ^ 2 * P.a 0, -(k ^ 2 * P.a 1), k ^ 3]

/-- Explicit coefficient expansion of the norm. -/
theorem normCoeffs_def : P.normCoeffs k =
  ![1, -P.a 0, P.b 0 - P.a 1, 3 * k + P.b 1 - P.c 0,
    P.b 2 - 2 * k * P.a 0 - P.c 1, k * P.b 0 - 2 * k * P.a 1 - P.c 2,
    3 * k ^ 2 + k * P.b 1 - P.c 3, k * P.b 2 - k ^ 2 * P.a 0, -(k ^ 2 * P.a 1), k ^ 3] := by rfl

/-- The norm is the polynomial encoded by its ten coefficients. -/
theorem norm_eq : P.norm k = ((degreeLTEquiv R 10).symm (P.normCoeffs k)).val := by
  simp [norm_def, normCoeffs, degreeLTEquiv, Fin.sum_univ_succ, offset_def,
    ← C_mul_X_pow_eq_monomial, map_ofNat]
  ring

/-- Reading off a coefficient of the computed norm. -/
theorem coeff_norm (i : Fin 10) : (P.norm k).coeff i = P.normCoeffs k i := by
  rw [P.norm_eq]
  exact congrFun ((degreeLTEquiv R 10).apply_symm_apply _) i

/-- Norms have degree at most nine, including after nonflat base change. -/
theorem degree_norm_lt : (P.norm k).degree < 10 := by
  rw [norm_eq]
  exact mem_degreeLT.mp ((degreeLTEquiv R 10).symm (P.normCoeffs k)).property

@[simp] theorem coeff_zero_norm : (P.norm k).coeff 0 = 1 :=
  (P.coeff_norm k 0).trans rfl

@[simp] theorem coeff_nine_norm : (P.norm k).coeff 9 = k ^ 3 :=
  (P.coeff_norm k 9).trans rfl

end Equation

end QPainleve.ToricQConnection.Cubic
