/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Basic

/-! # Naturality of the principal parts comparison in degree one -/

public section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {ι W : Type*} [AddCommGroup W] [Module R W]
    {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V)) (a : ∀ i, W →ₗ[R] P i) (p : ι → Prop)
    (hu : ∀ w, (∀ i, p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → a i w = 0) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

local notation "D" => LinearMap.pi a
variable {N : X.Modules} {W' : Type*} [AddCommGroup W'] [Module R W']
    (e' : W' ≃ₗ[R] Γ(N, U ⊓ V)) (f : M ⟶ N)
    (l : W → W') (hl : ∀ w, e' (l w) = f.app (U ⊓ V) (e w))

variable {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
    (b : ∀ i, W' →ₗ[R] Q i) (t : ∀ i, P i →ₗ[R] Q i)
    (ht : ∀ i w, t i (a i w) = b i (l w))
    (hu' : ∀ w, (∀ i, p i → b i w = 0) ↔ e' w ∈ range
      (sectionsRestrictionLinear N (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv' : ∀ w, (∀ i, ¬p i → b i w = 0) ↔ e' w ∈ range
      (sectionsRestrictionLinear N (homOfLE (inf_le_right : U ⊓ V ≤ V))))
variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))
    [DecidablePred p]
variable (hδ' : Surjective (mayerVietorisBoundaryLinear N U V hUV))

include hl ht in
/-- Maps on the individual principal parts induce the cohomology map on
the submodule of classes that vanish in both individual cokernels. -/
theorem cohomologyOneToCokernelPi_naturality (x : Cohomology M 1) :
    (range D).mapQ (range (LinearMap.pi b)) (LinearMap.piMap t)
      (by rintro _ ⟨w, rfl⟩; exact ⟨l w, funext fun i ↦ (ht i w).symm⟩)
      (cohomologyOneToCokernelPi hUV e a p hu hv hδ x) =
    cohomologyOneToCokernelPi hUV e' b p hu' hv' hδ' (cohomologyMapBaseLinear R X f 1 x) := by
  obtain ⟨s, rfl⟩ := hδ x
  obtain ⟨w, rfl⟩ := e.surjective s
  rw [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality, ← hl, cohomologyOneToCokernelPi_boundary,
    cohomologyOneToCokernelPi_boundary, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, toCokernelPi_apply, toCokernelPi_apply,
    Submodule.mapQ_apply]
  congr 1
  funext i
  by_cases h : p i <;> simp [h, ht]

end TauCeti.AlgebraicGeometry
