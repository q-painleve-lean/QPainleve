/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs

/-! # Inverses of semilinear equivalences -/

public section

@[simp] theorem LinearEquiv.equivLike_inv_eq_symm {R S M N : Type*}
    [Semiring R] [Semiring S] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : M ≃ₛₗ[σ] N) : EquivLike.inv e = e.symm := rfl
