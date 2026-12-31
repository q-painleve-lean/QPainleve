/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.LinearEquiv.Basic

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

/-- Evaluation after two extensions is bijective precisely when evaluation
at the corresponding vector over the top ring is bijective. -/
@[simp] theorem bijective_baseChange₂_baseChange₂_iff
    {T : Type*} [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (x : T ⊗[S] (S ⊗[R] L)) :
    Bijective ((b.baseChange₂ S).baseChange₂ T x) ↔
      Bijective (b.baseChange₂ T (AlgebraTensorModule.cancelBaseChange R S T T L x)) := by
  refine (LinearEquiv.bijective_iff_of_comp_eq
    (AlgebraTensorModule.cancelBaseChange R S T T V)
    (AlgebraTensorModule.cancelBaseChange R S T T W) ?_).symm
  exact LinearMap.ext (b.baseChange₂_baseChange₂_apply S x)

end LinearMap
