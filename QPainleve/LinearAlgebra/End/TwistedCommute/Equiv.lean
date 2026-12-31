/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs

/-! # Reversing a twisted intertwiner -/

public section

/-- An intertwining identity up to a scalar can be read in reverse by
placing the scalar on the other side of the identity. No inverse of the
scalar is needed. -/
theorem LinearEquiv.apply_eq_smul_iff_symm {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (T : M → M) (U : N → N) (q : R) :
    (∀ x, e (T x) = q • U (e x)) ↔ ∀ y, T (e.symm y) = q • e.symm (U y) := by
  rw [e.surjective.forall]
  simp only [LinearEquiv.symm_apply_apply, ← map_smul, LinearEquiv.eq_symm_apply]
