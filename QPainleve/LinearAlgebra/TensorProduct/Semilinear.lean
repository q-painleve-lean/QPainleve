/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-! # Semilinear maps under scalar extension -/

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

/-- A semilinear bijection stays bijective under scalar extension along
compatible scalar isomorphisms. No flatness assumption is needed. -/
theorem LinearMap.bijective_baseChangeₛₗ {R S A B M N : Type*}
    [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B] [Algebra R A] [Algebra S B]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ']
    {τ : A →+* B} {τ' : B →+* A} [RingHomInvPair τ τ']
    (f : M →ₛₗ[σ] N) (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r))
    (hf : Function.Bijective f) : Function.Bijective (f.baseChangeₛₗ (τ := τ) h) := by
  let := RingHomInvPair.symm σ σ'
  let := RingHomInvPair.symm τ τ'
  let e := LinearEquiv.ofBijective f hf
  have he : e.toLinearMap = f := by ext; rfl
  rw [← he, ← LinearEquiv.coe_baseChangeₛₗ, LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.bijective _
