/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic

/-! # Tensoring with a pure cyclic submodule -/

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
