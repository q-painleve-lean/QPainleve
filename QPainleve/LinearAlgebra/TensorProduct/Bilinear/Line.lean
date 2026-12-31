/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Evaluating a bilinear map on a generator of a line -/

public section

open Function Module

namespace LinearMap

variable {R L V W : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- A trivialization of the first factor identifies bijectivity of the tensor
map with bijectivity of evaluation at the corresponding generator. -/
theorem bijective_lift_iff_of_bijective_toSpanSingleton (b : L →ₗ[R] V →ₗ[R] W)
    {x : L} (hx : Bijective (toSpanSingleton R L x)) :
    Bijective (TensorProduct.lift b) ↔ Bijective (b x) := by
  let e := (TensorProduct.lid R V).symm.trans ((LinearEquiv.ofBijective _ hx).rTensor V)
  rw [← Bijective.of_comp_iff _ e.bijective]
  have he : TensorProduct.lift b ∘ e = b x := by
    funext y
    simp [e]
  rw [he]

/-- On a one-dimensional vector space any nonzero vector can be used
to test the bilinear pairing. -/
theorem bijective_lift_iff_of_finrank_eq_one {K U : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module K V] [Module K W]
    (b : U →ₗ[K] V →ₗ[K] W) (h : finrank K U = 1) {x : U} (hx : x ≠ 0) :
    Bijective (TensorProduct.lift b) ↔ Bijective (b x) := by
  apply bijective_lift_iff_of_bijective_toSpanSingleton
  exact ⟨fun _ _ he ↦ smul_left_injective K hx he, (finrank_eq_one_iff_of_ne_zero' x hx).mp h⟩

end LinearMap
