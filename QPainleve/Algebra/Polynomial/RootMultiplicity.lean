/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision

/-! # Root multiplicity in a monomial -/

public section

namespace Polynomial

/-- A power of `X` has multiplicity its exponent at zero and zero elsewhere. -/
theorem rootMultiplicity_X_pow {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (x : R) (n : ℕ) :
    rootMultiplicity x (X ^ n) = if x = 0 then n else 0 := by
  split
  · next hx =>
      subst x
      simpa using rootMultiplicity_X_sub_C_pow (0 : R) n
  · next hx =>
      exact rootMultiplicity_eq_zero (by simp [IsRoot.def, pow_ne_zero _ hx])

end Polynomial
