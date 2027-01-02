/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs

/-! # Semilinear equivalences from additive equivalences -/

public section

@[simp] theorem LinearEquiv.equivLike_inv_eq_symm {R S M N : Type*}
    [Semiring R] [Semiring S] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : M ≃ₛₗ[σ] N) : EquivLike.inv e = e.symm := rfl

namespace AddEquiv

variable {R S M N : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    {E : Type*} [EquivLike E M N] [AddEquivClass E M N] (e : E)
    (h : ∀ r : R, ∀ x, e (r • x) = σ r • e x)

/-- Bundle an additive equivalence respecting the specified scalar twist. -/
def toSemilinearEquiv : M ≃ₛₗ[σ] N :=
  { AddEquivClass.toAddEquiv e with map_smul' := h }

@[simp] theorem coe_toSemilinearEquiv : ⇑(toSemilinearEquiv e h) = e := by rfl

@[simp] theorem coe_toSemilinearEquiv_symm :
    ⇑(toSemilinearEquiv e h).symm = EquivLike.inv e := by rfl

end AddEquiv
