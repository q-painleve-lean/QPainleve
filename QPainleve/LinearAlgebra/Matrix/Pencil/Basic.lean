/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Linear and quadratic matrix pencils -/

public section

namespace Matrix

variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {E : Matrix n n R} {M N : Matrix n m R}

/-- At a regular scalar, a linear pencil annihilated by `x • 1 - E` has value
`E * M` whenever its constant coefficient is annihilated by `E`. -/
theorem linear_vanish {x : R} (hx : IsLeftRegular x) (h₀ : E * N = 0)
    (h : (x • 1 - E) * (x • M + N) = 0) : x • M + N = E * M := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add E, h₀, add_zero,
    Matrix.mul_smul, sub_eq_zero] at h
  exact hx.matrix h

/-- Left division by a monic linear pencil gives an explicit constant remainder. -/
theorem quadratic_eq_mul_add_remainder (E : Matrix n n R) (K M N : Matrix n m R)
    (x : R) :
    x ^ 2 • K + x • M + N =
      (x • 1 - E) * (x • K + (M + E * K)) +
        (N + E * (M + E * K)) := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul,
    smul_add, Matrix.mul_add E, Matrix.mul_smul, sq]
  abel

/-- At a singular matrix, the adjugate kills the product with any quotient,
so the pole condition passes to the remainder. -/
theorem adjugate_mul_remainder_eq_zero {Q S : Matrix n m R} {x : R}
    (hdet : (x • 1 - E).det = 0)
    (hpole : Matrix.adjugate (x • 1 - E) * ((x • 1 - E) * Q + S) = 0) :
    Matrix.adjugate (x • 1 - E) * S = 0 := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, adjugate_mul, hdet, zero_smul, Matrix.zero_mul,
    zero_add] at hpole
  exact hpole

omit [Fintype n] [DecidableEq n] in
/-- Subtracting a product with the same leading coefficient gives a linear pencil. -/
theorem quadratic_sub_mul_linear {K L : Matrix n m R} {F : Matrix m m R}
    [Fintype m] [DecidableEq m] (x : R) :
    x ^ 2 • K + x • M + N - (x • K + L) * (x • 1 - F) =
      x • (M - (L - K * F)) + (N + L * F) := by
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul,
    Matrix.add_mul, Matrix.smul_mul, smul_sub, smul_sub, sq]
  abel

end Matrix
