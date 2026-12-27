/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Sign bounds on dot products
-/

public section

/-- The nonpositive part of a vector has nonpositive pairing with any
nonnegative vector. -/
theorem dotProduct_inf_zero_nonpos {ι R : Type*} [Fintype ι] [Semiring R]
    [Lattice R] [IsOrderedRing R] (b : ι → R) {d : ι → R} (hd : 0 ≤ d) :
    (b ⊓ 0) ⬝ᵥ d ≤ 0 := by
  simpa using dotProduct_le_dotProduct_of_nonneg_right
    (show b ⊓ 0 ≤ 0 from inf_le_right) hd
