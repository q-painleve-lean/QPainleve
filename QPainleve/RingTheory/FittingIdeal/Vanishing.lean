/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.Content
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # The ideal cutting out vanishing of a linear map after base change -/

public section

namespace LinearMap

open scoped TensorProduct

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Projective R N] (f : M →ₗ[R] N)

/-- The entries of a map into a projective module vanish exactly when the map does. -/
@[simp] theorem minorsIdeal_one_range_eq_bot_iff : f.range.minorsIdeal 1 = ⊥ ↔ f = 0 := by
  rw [Submodule.minorsIdeal_one_eq_bot_iff (Module.eval_apply_injective R), range_eq_bot]

/-- The order-one minors of the image cut out the base changes on which
the map vanishes. No finiteness of the source is required. -/
theorem minorsIdeal_one_range_le_ker_iff (S : Type*) [CommSemiring S] [Algebra R S] :
    f.range.minorsIdeal 1 ≤ RingHom.ker (algebraMap R S) ↔ f.baseChange S = 0 := by
  rw [(TensorProduct.isBaseChange R N S).minorsIdeal_one_le_ker_iff]
  constructor
  · exact fun h ↦ LinearMap.ext_one_tmul fun x ↦ h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    exact LinearMap.congr_fun h (1 ⊗ₜ[R] x)

end LinearMap
