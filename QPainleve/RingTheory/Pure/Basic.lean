/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic

/-! # Pure linear maps and submodules -/

public section

open scoped TensorProduct

/-- Tensoring with a generator of a pure copy of the ground ring is injective
on every module. -/
theorem LinearMap.IsPure.injective_tmul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {e : M} (hp : (LinearMap.toSpanSingleton R M e).IsPure)
    (T : Type*) [AddCommGroup T] [Module R T] :
    Function.Injective fun t : T ↦ t ⊗ₜ[R] e := by
  have hi := (hp.lTensor_injective T).comp (TensorProduct.rid R T).symm.injective
  simpa only [Function.comp_def, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
    LinearMap.toSpanSingleton_apply, one_smul] using hi

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The image of a pure map is a pure submodule. -/
theorem LinearMap.IsPure.range_subtype {N : Type*} [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (h : f.IsPure) : f.range.subtype.IsPure := by
  let e := LinearEquiv.ofInjective f h.injective
  have he : f.range.subtype = f ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun x ↦ (LinearEquiv.ofInjective_symm_apply _ x).symm
  rw [he]
  exact h.comp e.symm.isPure

/-- The extension of a pure submodule is pure over every coefficient algebra. -/
theorem Submodule.isPure_subtype_baseChange (S : Type*) [CommRing S] [Algebra R S]
    {U : Submodule R M} (h : U.subtype.IsPure) :
    (U.baseChange S).subtype.IsPure (M := ↥(U.baseChange S)) :=
  (h.baseChange S).range_subtype
