/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.GroupTheory.GroupAction.Pointwise

/-! # The submodule spanned by a semilinear image -/

public section

open Submodule

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S}

/-- Taking the span of the image is left adjoint to preimage even when the
scalar homomorphism is not surjective. -/
theorem LinearMap.gc_span_image_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (fun V : Submodule R M ↦ span S (f '' (V : Set M))) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

open scoped Pointwise

/-- Scalar multiplication commutes with extending a submodule along a semilinear map. -/
theorem LinearMap.span_image_smul {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) (z : R) (P : Submodule R M) :
    span S (f '' (z • P : Submodule R M)) = σ z • span S (f '' P) := by
  rw [coe_pointwise_smul, image_smul_setₛₗ f, span_smul]
