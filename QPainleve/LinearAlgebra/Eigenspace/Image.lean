/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Eigenspace.Independent
import QPainleve.LinearAlgebra.Submodule.SpanImage
import QPainleve.Order.GaloisConnection
import QPainleve.Order.SupIndep

/-! # Images of primary components under intertwining maps -/

public section

open Module.End

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {T : Module.End R M} {U : Module.End S N}
    {σ : R →+* S}

/-- A semilinear intertwiner transports generalized eigenvectors, without any
surjectivity assumption on the scalar homomorphism. -/
theorem LinearMap.mapsTo_genEigenspace (f : M →ₛₗ[σ] N) (hf : U.comp f = f.comp T)
    (μ : R) (n : ℕ∞) :
    Set.MapsTo f (T.genEigenspace μ n) (U.genEigenspace (σ μ) n) := by
  have h : Function.Semiconj f ⇑(T - μ • (1 : Module.End R M))
      ⇑(U - σ μ • (1 : Module.End S N)) := by
    intro x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
      f.map_smulₛₗ, show f (T x) = U (f x) from LinearMap.congr_fun hf.symm x]
  intro x hx
  obtain ⟨k, hk, hx⟩ := mem_genEigenspace.mp hx
  refine mem_genEigenspace.mpr ⟨k, hk, ?_⟩
  rw [LinearMap.mem_ker, pow_apply_eq_iterate] at hx ⊢
  rw [← h.iterate_right k x, hx, map_zero]

namespace Submodule

variable (P : Submodule R M) {a : ι → R} {f : M →ₛₗ[σ] N}

/-- For any semilinear intertwiner, taking the span of the image commutes
with extracting a primary component separated from the others in the target. -/
theorem span_image_inf_genEigenspace (n : ι → ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) (n i)) = P) (hf : U.comp f = f.comp T)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (σ (a i) - σ (a j))) :
    span S (f '' ↑(P ⊓ T.genEigenspace (a j) (n j))) =
      span S (f '' ↑P) ⊓ U.genEigenspace (σ (a j)) (n j) :=
  (gc_span_image_comap f).l_inf_of_disjoint he
    (B := fun i ↦ U.genEigenspace (σ (a i)) (n i))
    (fun i ↦ (gc_span_image_comap f _ _).mpr fun _ hx ↦
      LinearMap.mapsTo_genEigenspace f hf (a i) (n i) hx.2) j
    (U.disjoint_genEigenspace_iSup_of_isUnit_sub n (a := fun i ↦ σ (a i)) j hu)

/-- The primary parts of a decomposed submodule map onto the primary
parts of its image. The intertwiner need not be injective. -/
theorem map_inf_genEigenspace [RingHomSurjective σ] (n : ι → ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) (n i)) = P) (hf : U.comp f = f.comp T)
    (j : ι) (hu : ∀ i, i ≠ j → IsUnit (σ (a i) - σ (a j))) :
    (P ⊓ T.genEigenspace (a j) (n j)).map f = P.map f ⊓ U.genEigenspace (σ (a j)) (n j) := by
  simpa only [← map_coe, span_eq] using P.span_image_inf_genEigenspace n he hf j hu

/-- Test containment component by component along an arbitrary semilinear
intertwiner. Only the source has to split. -/
theorem le_comap_iff_forall_genEigenspace (n : ι → ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) (n i)) = P) (hf : U.comp f = f.comp T)
    {Q : Submodule S N} :
    P ≤ Q.comap f ↔
      ∀ i, P ⊓ T.genEigenspace (a i) (n i) ≤ (Q ⊓ U.genEigenspace (σ (a i)) (n i)).comap f := by
  have gc := gc_span_image_comap f
  rw [← gc, gc.l_le_iff_of_iSup_eq he (B := fun i ↦ U.genEigenspace (σ (a i)) (n i))]
  · exact forall_congr' fun i ↦ gc _ _
  · exact fun i ↦ (gc _ _).mpr fun _ hx ↦ LinearMap.mapsTo_genEigenspace f hf (a i) (n i) hx.2

/-- Containment of the image of a decomposed submodule is tested
component by component. Only the source has to split. -/
theorem map_le_iff_forall_genEigenspace [RingHomSurjective σ] (n : ι → ℕ∞)
    (he : (⨆ i, P ⊓ T.genEigenspace (a i) (n i)) = P) (hf : U.comp f = f.comp T)
    {Q : Submodule S N} :
    P.map f ≤ Q ↔
      ∀ i, (P ⊓ T.genEigenspace (a i) (n i)).map f ≤ Q ⊓ U.genEigenspace (σ (a i)) (n i) := by
  simp only [map_le_iff_le_comap, P.le_comap_iff_forall_genEigenspace n he hf]

end Submodule
