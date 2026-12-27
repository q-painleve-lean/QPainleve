/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Negation of a perfect pairing

Negating a pairing is equivalent to negating its left input.
-/

public section

namespace LinearMap.IsPerfPair

/-- A perfect pairing remains perfect under negation. -/
instance neg {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p : M →ₗ[R] N →ₗ[R] R} [p.IsPerfPair] :
    (-p).IsPerfPair := by
  convert LinearMap.IsPerfPair.compl₁₂ p (LinearEquiv.neg R) (LinearEquiv.refl R _) using 1
  ext x y
  simp

end LinearMap.IsPerfPair
