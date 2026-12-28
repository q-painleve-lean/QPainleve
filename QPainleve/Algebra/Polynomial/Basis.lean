/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basis

/-! # Coordinates in the monomial basis -/

public section

open Polynomial

/-- Coordinates in the standard monomial basis are the polynomial coefficients. -/
@[simp] theorem Polynomial.basisMonomials_repr_apply {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    (basisMonomials R).repr p n = p.coeff n := by rfl
