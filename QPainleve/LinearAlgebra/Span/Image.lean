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

/-- If taking spans preserves the intersection of the pairwise bounds,
compatibility on incomparable rows suffices for the simultaneous bounds. -/
theorem Submodule.span_image_iInf_inf_of_span_image_iInf {ι : Sort*} {f : M → N}
    (U V : ι → Submodule R M)
    (hd : span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) =
      ⨅ i, span S (f '' (U i ⊓ V i : Submodule R M)))
    (he : ∀ i, ¬ U i ≤ V i → ¬ V i ≤ U i → span S (f '' U i) ⊓ span S (f '' V i) =
      span S (f '' (U i ⊓ V i : Submodule R M))) :
    span S (f '' (⨅ i, U i : Submodule R M)) ⊓ span S (f '' (⨅ i, V i : Submodule R M)) =
      span S (f '' (⨅ i, U i ⊓ V i : Submodule R M)) := by
  refine le_antisymm ?_ (le_inf (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
    (iInf_mono fun _ ↦ inf_le_left)))) (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr
      (iInf_mono fun _ ↦ inf_le_right)))))
  rw [hd]
  refine le_iInf fun i ↦ ?_
  by_cases h : U i ≤ V i
  · rw [inf_eq_left.mpr h]
    exact inf_le_left.trans (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le U i))))
  by_cases k : V i ≤ U i
  · rw [inf_eq_right.mpr k]
    exact inf_le_right.trans (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le V i))))
  rw [← he i h k]
  exact inf_le_inf (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le U i))))
    (span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr (iInf_le V i))))

/-- Taking the span of the image is left adjoint to preimage even when the
scalar homomorphism is not surjective. -/
theorem LinearMap.gc_span_image_comap (f : M →ₛₗ[σ] N) :
    GaloisConnection (fun V : Submodule R M ↦ span S (f '' (V : Set M))) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff
