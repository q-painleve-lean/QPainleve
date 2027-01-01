/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-! # The canonical semilinear map into a scalar extension -/

public section

open TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (S : Type*) [Semiring S] [Algebra R S]

/-- The canonical semilinear map is natural in the module. -/
theorem LinearMap.baseChange_comp_mkSemilinear (f : M →ₗ[R] N) :
    (f.baseChange S).comp (mkSemilinear R S) = (mkSemilinear R S).comp f := by
  ext x
  simp

/-- Scalar extension is the span of the canonical semilinear image. -/
theorem Submodule.baseChange_eq_span_image_mkSemilinear (P : Submodule R M) :
    P.baseChange S = Submodule.span S (mkSemilinear R S '' (P : Set M)) := by
  have hm : ⇑(TensorProduct.mk R S M 1) = ⇑(mkSemilinear R S) :=
    funext fun x ↦ (mkSemilinear_apply R S x).symm
  rw [baseChange_eq_span, map_coe, hm]
