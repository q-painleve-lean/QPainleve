/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.BaseChange

/-! # Scalar extension of the linearization of a bilinear map -/

public section

open Function TensorProduct

namespace LinearMap

variable {R L V W : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (b : L →ₗ[R] V →ₗ[R] W) (S : Type*) [CommSemiring S] [Algebra R S]

/-- Linearizing after extension gives the same map as extending the
linearization, after distributing scalars over the tensor product. -/
theorem lift_baseChange₂ :
    TensorProduct.lift (b.baseChange₂ S) = (TensorProduct.lift b).baseChange S ∘ₗ
      (AlgebraTensorModule.distribBaseChange R S L V).symm.toLinearMap := by
  ext
  simp

/-- Test the extended linearization on the tensor product of the extended factors. -/
@[simp] theorem bijective_lift_baseChange₂_iff :
    Bijective (TensorProduct.lift (b.baseChange₂ S)) ↔
      Bijective ((TensorProduct.lift b).baseChange S) := by
  rw [lift_baseChange₂]
  exact Bijective.of_comp_iff _ (AlgebraTensorModule.distribBaseChange R S L V).symm.bijective

end LinearMap
