/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Span.Defs

/-! # The submodule spanned by a semilinear image -/

public section

namespace Submodule

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S}

/-- Taking the span of the image is left adjoint to preimage even when the
scalar homomorphism is not surjective. -/
theorem gc_span_image_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (fun V : Submodule R M ↦ span S (f '' (V : Set M))) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

end Submodule
