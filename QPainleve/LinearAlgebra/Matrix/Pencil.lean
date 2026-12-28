/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Cancellation in a linear matrix pencil -/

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

end Matrix
