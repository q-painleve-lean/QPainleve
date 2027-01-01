/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower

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

/-- Extending scalars commutes with scaling a set, even when the map
does not exhibit a base change. -/
theorem LinearMap.span_image_smul {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N) (z : R) (P : Set M) :
    span S (f '' (z • P : Set M)) = algebraMap R S z • span S (f '' P) := by
  rw [← span_smul]
  congr 1
  exact Set.image_comm (g := (z • ·)) (g' := (algebraMap R S z • ·))
    (fun x ↦ by rw [map_smul, IsScalarTower.algebraMap_smul])

/-- A scalar multiple of the entire module extends to the corresponding
multiple of the target module. -/
theorem LinearMap.span_image_smul_top {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[R] N)
    (hf : span S (Set.range f) = ⊤) (z : R) :
    span S (f '' (z • (⊤ : Submodule R M) : Submodule R M)) =
      algebraMap R S z • (⊤ : Submodule S N) := by
  rw [coe_pointwise_smul, show (↑(⊤ : Submodule R M) : Set M) = Set.univ from rfl,
    f.span_image_smul, Set.image_univ, hf]
