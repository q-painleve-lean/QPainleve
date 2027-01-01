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

/-- A scalar multiple of the entire module extends to the corresponding
multiple of the target module. -/
theorem LinearMap.span_image_smul_top {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] {σ : R →+* S}
    (f : M →ₛₗ[σ] N) (hf : span S (Set.range f) = ⊤) (z : R) :
    span S (f '' (z • ⊤ : Submodule R M)) = σ z • (⊤ : Submodule S N) := by
  rw [coe_pointwise_smul, show (↑(⊤ : Submodule R M) : Set M) = Set.univ from rfl,
    image_smul_setₛₗ f, span_smul, Set.image_univ, hf]
