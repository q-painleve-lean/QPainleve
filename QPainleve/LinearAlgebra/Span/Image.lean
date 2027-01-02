/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # The submodule spanned by a semilinear image -/

public section

open Submodule

/-- An additive map carrying every source scalar action to a target scalar
action preserves the span of the image when the source set is enlarged to its span. -/
theorem AddMonoidHom.span_image_span_of_map_smul {R S M N : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (f : M →+ N)
    (hf : ∀ r : R, ∃ t : S, ∀ x, f (r • x) = t • f x) (s : Set M) :
    span S (f '' (span R s : Set M)) = span S (f '' s) := by
  refine le_antisymm ?_ (span_mono (Set.image_mono subset_span))
  refine span_le.mpr (Set.image_subset_iff.mpr fun x hx ↦ ?_)
  change f x ∈ span S (f '' s)
  induction hx using span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    obtain ⟨t, ht⟩ := hf r
    rw [ht]
    exact Submodule.smul_mem _ _ hx

open scoped Pointwise in
/-- An intertwining function carries a scaled set to an image whose span
is the corresponding translate. No additive structure on the source is needed. -/
theorem Function.Semiconj.span_image_smul {M N A B : Type*} [SMul A M] [Monoid B]
    [AddCommMonoid N] [DistribMulAction B N] {f : M → N} {u : A} {v : B}
    (h : Function.Semiconj f (u • ·) (v • ·)) (S : Type*) [Semiring S] [Module S N]
    [SMulCommClass B S N] (s : Set M) :
    Submodule.span S (f '' (u • s)) = v • Submodule.span S (f '' s) := by
  rw [← Set.image_smul, Set.image_comm h, Set.image_smul, Submodule.span_smul]

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S}

/-- Taking the span of the image is left adjoint to preimage even when the
scalar homomorphism is not surjective. -/
theorem LinearMap.gc_span_image_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (fun V : Submodule R M ↦ span S (f '' (V : Set M))) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

open scoped Pointwise in
/-- A semilinear map carries a scalar multiple of the whole module to
the scaled span of its range. -/
theorem LinearMap.span_image_smul_top {R S M N : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {σ : R →+* S} (f : M →ₛₗ[σ] N) (r : R) :
    span S (f '' (↑(r • (⊤ : Submodule R M)) : Set M)) = σ r • span S (Set.range f) := by
  simpa only [Submodule.coe_pointwise_smul, Submodule.top_coe, Set.image_univ] using
    Function.Semiconj.span_image_smul (f := ⇑f) (u := r) (v := σ r)
      (fun x ↦ f.map_smulₛₗ r x) S Set.univ
