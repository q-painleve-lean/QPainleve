/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Sequence
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic

/-! # Degree-zero comparisons after scalar extension

A flat diagonal cokernel preserves exactness. To identify the new kernel
it then suffices for restriction to remain injective over the chosen algebra.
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

variable [Finite ι] (S : Type*) [Ring S] [Algebra R S]

local notation "D" => (LinearMap.pi fun i ↦ Submodule.mkQ (A i))
local notation "Dₛ" => (LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange S (A i)))

attribute [local instance] Submodule.extendedGroup

include hUV hu hv

/-- If restriction remains injective after base change, extended global sections
identify with the recomputed kernel. No flatness of the principal parts is required. -/
theorem existsUnique_cohomologyZeroEquivKerBaseChange_of_injective_baseChange
    (hiS : Injective ((cohomologyZeroRestriction e).baseChange S))
    [Flat R ((∀ i, W ⧸ A i) ⧸ range D)] :
    ∃! c : S ⊗[R] Cohomology M 0 ≃ₗ[S] ker Dₛ,
      ∀ s x, (c (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] cohomologyZeroRestriction e x := by
  have he := exact_cohomologyZeroRestriction_pi hUV e (fun i ↦ (A i).mkQ) p
    (by simpa using hu) (by simpa using hv)
  let b := he.piMkQKerBaseChangeEquiv S hiS
  refine existsUnique_of_exists_of_unique ⟨b, ?_⟩ ?_
  · intro s x
    exact (he.coe_piMkQKerBaseChangeEquiv S hiS _).trans
      (LinearMap.baseChange_tmul _ s x)
  · intro c₁ c₂ h₁ h₂
    apply LinearEquiv.toLinearMap_injective
    ext x
    exact (h₁ _ x).trans (h₂ _ x).symm

/-- Pure restriction, in particular split restriction, identifies the kernel
after every scalar extension. -/
theorem existsUnique_cohomologyZeroEquivKerBaseChange_of_isPure
    (hp : (cohomologyZeroRestriction e).IsPure)
    [Flat R ((∀ i, W ⧸ A i) ⧸ range D)] :
    ∃! c : S ⊗[R] Cohomology M 0 ≃ₗ[S] ker Dₛ,
      ∀ s x, (c (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] cohomologyZeroRestriction e x := by
  exact existsUnique_cohomologyZeroEquivKerBaseChange_of_injective_baseChange
    hUV e A p hu hv S (hp.lTensor_injective S)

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
  exact existsUnique_cohomologyZeroEquivKerBaseChange_of_isPure hUV e A p hu hv S
    (LinearMap.isPure_of_exact_of_flat ((cohomologyZeroRestriction_injective_iff e).mpr hi)
      he.rangeRestrict (D).surjective_rangeRestrict)

end TauCeti.AlgebraicGeometry
