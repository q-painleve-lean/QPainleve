/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Testing a semilinear intertwiner on generators -/

public section

namespace LinearMap

/-- Two semilinear composites with the same scalar map agree as soon
as they agree on a spanning family. The scalar endomorphisms of the
source and target can differ. -/
theorem semiconj_iff_of_span_range_eq_top
    {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {ρ : R →+* R} {τ : S →+* S} {σ μ : R →+* S}
    [RingHomCompTriple ρ σ μ] [RingHomCompTriple σ τ μ]
    (f : M →ₛₗ[σ] N) (a : M →ₛₗ[ρ] M) (b : N →ₛₗ[τ] N)
    {ι : Sort*} {s : ι → M} (hs : Submodule.span R (Set.range s) = ⊤) :
    Function.Semiconj f a b ↔ ∀ t, f (a (s t)) = b (f (s t)) := by
  refine ⟨fun h t ↦ h _, fun h ↦ ?_⟩
  have hc : f.comp a = b.comp f := LinearMap.ext_on_range hs h
  exact DFunLike.congr_fun hc

end LinearMap
