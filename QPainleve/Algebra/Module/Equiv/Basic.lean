/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
import TauCeti.Logic.Equiv.Basic

/-! # Basic lemmas for linear equivalences -/

public section

namespace LinearEquiv

/-- Inverting both equivalences in a commuting square of linear maps
preserves commutativity. -/
theorem comp_toLinearMap_eq_toLinearMap_comp_iff
    {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {σ' : S →+* R}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {M₁ M₂ N₁ N₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
    [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R M₁] [Module R M₂] [Module S N₁] [Module S N₂]
    (a : M₁ ≃ₛₗ[σ] N₁) (b : M₂ ≃ₛₗ[σ] N₂) (v : M₁ →ₗ[R] M₂) (w : N₁ →ₗ[S] N₂) :
    w.comp a.toLinearMap = b.toLinearMap.comp v ↔
      v.comp a.symm.toLinearMap = b.symm.toLinearMap.comp w := by
  rw [← LinearMap.coe_injective.eq_iff, ← LinearMap.coe_injective.eq_iff]
  exact eq_comm.trans ((Equiv.comp_eq_comp_iff_symm_comp_eq_comp_symm
    a.toEquiv b.toEquiv v w).trans eq_comm)

end LinearEquiv
