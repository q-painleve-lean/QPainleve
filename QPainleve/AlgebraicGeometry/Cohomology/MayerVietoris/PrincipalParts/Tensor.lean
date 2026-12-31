/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Sequence
import TauCeti.RingTheory.Flat.Extensions

/-! # Recomputing a diagonal presentation of cohomology after scalar extension

The submodules are extended as images. In degree one neither the
cohomology nor the coefficient algebra is assumed flat. In degree zero
flatness of first cohomology and of the principal parts suffices.
-/

public noncomputable section

open CategoryTheory Function LinearMap Module TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {ι W : Type*} [AddCommGroup W] [Module R W]
    (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V)) (A : ι → Submodule R W) (p : ι → Prop)
    (hu : ∀ w, (∀ i, p i → w ∈ A i) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w, (∀ i, ¬p i → w ∈ A i) ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))
    (su : Surjective (LinearMap.pi fun i : Subtype p ↦ (A i).mkQ))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i).mkQ))
    [Finite ι] (S : Type*) [Ring S] [Algebra R S]

local notation "D" => (LinearMap.pi fun i ↦ Submodule.mkQ (A i))
local notation "Dₛ" => (LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange S (A i)))

attribute [local instance] Submodule.extendedGroup

include hUV hu hv hδ su sv

/-- After any scalar extension the simultaneous cokernel still computes
the extended first cohomology. The comparison is uniquely determined by
the boundary classes of sections on the overlap. -/
theorem existsUnique_cohomologyOneEquivCokernelBaseChange [DecidablePred p] :
    ∃! c : S ⊗[R] Cohomology M 1 ≃ₗ[S]
        ((∀ i, (S ⊗[R] W) ⧸ (A i).baseChange S) ⧸ range Dₛ),
      ∀ s w, c (s ⊗ₜ[R] mayerVietorisBoundaryLinear M U V hUV (e w)) =
        Submodule.Quotient.mk (fun i ↦ if p i then 0 else ((A i).baseChange S).mkQ
          (s ⊗ₜ[R] w)) := by
  let c := (cokernelPiEquivCohomologyOne hUV e (fun i ↦ (A i).mkQ) p
    (by simpa using hu) (by simpa using hv) hδ su sv).symm
  let b := c.baseChange R S _ _ ≪≫ₗ Submodule.piMkQCokernelBaseChange S A
  refine existsUnique_of_exists_of_unique ⟨b, ?_⟩ ?_
  · intro s w
    simp only [b, c, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      cokernelPiEquivCohomologyOne_symm_apply, cohomologyOneToCokernelPi_boundary,
      LinearEquiv.symm_apply_apply, toCokernelPi_apply, Submodule.piMkQCokernelBaseChange_tmul_mk,
      Submodule.mkQ_apply]
    congr 1
    funext i
    by_cases h : p i <;> simp [h]
  · intro c₁ c₂ h₁ h₂
    apply LinearEquiv.toLinearMap_injective
    ext x
    obtain ⟨s, rfl⟩ := hδ x
    obtain ⟨w, rfl⟩ := e.surjective s
    exact (h₁ _ w).trans (h₂ _ w).symm

omit hδ su sv in
/-- Flat principal parts and a flat full diagonal cokernel suffice for the
degree-zero comparison, even if some local principal parts do not lift. -/
theorem existsUnique_cohomologyZeroEquivKerBaseChange_of_flat_cokernel
    (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))
    [Flat R (∀ i, W ⧸ A i)] [Flat R ((∀ i, W ⧸ A i) ⧸ range D)] :
    ∃! c : S ⊗[R] Cohomology M 0 ≃ₗ[S] ker Dₛ,
      ∀ s x, (c (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] cohomologyZeroRestriction e x := by
  have := (range D).flat_of_flat_quotient
  have he := exact_cohomologyZeroRestriction_pi hUV e (fun i ↦ (A i).mkQ) p
    (by simpa using hu) (by simpa using hv)
  have hiS := lTensor_injective_of_exact_of_flat _ (D).surjective_rangeRestrict _
    ((cohomologyZeroRestriction_injective_iff e).mpr hi) he.rangeRestrict S
  let b := he.piMkQKerBaseChangeEquiv S hiS
  refine existsUnique_of_exists_of_unique ⟨b, ?_⟩ ?_
  · intro s x
    exact (he.coe_piMkQKerBaseChangeEquiv S hiS _).trans
      (LinearMap.baseChange_tmul _ s x)
  · intro c₁ c₂ h₁ h₂
    apply LinearEquiv.toLinearMap_injective
    ext x
    exact (h₁ _ x).trans (h₂ _ x).symm

/-- If the principal parts and first cohomology are flat, the original
restriction of sections gives the kernel after arbitrary base change. -/
theorem existsUnique_cohomologyZeroEquivKerBaseChange
    (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))
    [Flat R (∀ i, W ⧸ A i)] [Flat R (Cohomology M 1)] :
    ∃! c : S ⊗[R] Cohomology M 0 ≃ₗ[S] ker Dₛ,
      ∀ s x, (c (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] cohomologyZeroRestriction e x := by
  classical
  have hc := cokernelPiEquivCohomologyOne hUV e (fun i ↦ (A i).mkQ) p
    (by simpa using hu) (by simpa using hv) hδ su sv
  have : Flat R ((∀ i, W ⧸ A i) ⧸ range D) := Flat.of_linearEquiv hc
  exact existsUnique_cohomologyZeroEquivKerBaseChange_of_flat_cokernel hUV e A p hu hv S hi

end TauCeti.AlgebraicGeometry
