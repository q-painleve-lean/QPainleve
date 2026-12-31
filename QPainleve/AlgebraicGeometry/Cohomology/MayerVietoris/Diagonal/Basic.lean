/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.PrincipalParts.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero
import TauCeti.LinearAlgebra.Pi

/-! # Computing cohomology with a diagonal of principal parts -/

public noncomputable section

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
local notation "F" => LinearMap.pi fun i : Subtype p ↦ a (Subtype.val i)
local notation "G" => LinearMap.pi fun i : {i // ¬p i} ↦ a (Subtype.val i)

include hUV hu hv in
/-- Global extensions are exactly the overlap values whose principal parts
all vanish. The overlap need not detect equality of global sections. -/
theorem exact_cohomologyZeroRestriction_pi :
    Function.Exact (cohomologyZeroRestriction e) (D) := by
  classical
  have he := exact_cohomologyZeroRestriction_prod (f := F) (g := G) hUV e
    (fun w ↦ by rw [← hu]; simp [funext_iff]) (fun w ↦ by rw [← hv]; simp [funext_iff])
  intro w
  rw [← he w, ← (LinearEquiv.piEquivPiSubtypeProd R p P).map_eq_zero_iff,
    LinearEquiv.piEquivPiSubtypeProd_apply]
  rfl

variable (hi : Injective (M.presheaf.map (U ⊓ V).leTop.op))

/-- The diagonal kernel recovers degree-zero cohomology as soon as the
overlap detects global sections. -/
def cohomologyZeroEquivKerPi : Cohomology M 0 ≃ₗ[R] ker D :=
  (exact_cohomologyZeroRestriction_pi hUV e a p hu hv).linearEquivOfInjective
    ((cohomologyZeroRestriction_injective_iff e).mpr hi)

local notation "E₀" => cohomologyZeroEquivKerPi hUV e a p hu hv hi

@[simp] theorem cohomologyZeroEquivKerPi_apply (x : Cohomology M 0) :
    ((E₀) x).val = e.symm (M.presheaf.map (U ⊓ V).leTop.op (cohomologyZeroEquiv M x)) := by
  rw [cohomologyZeroEquivKerPi, Function.Exact.coe_linearEquivOfInjective_apply,
    cohomologyZeroRestriction_apply]

@[simp] theorem cohomologyZeroEquivKerPi_symm_apply (w : ker D) :
    M.presheaf.map (U ⊓ V).leTop.op (cohomologyZeroEquiv M ((E₀).symm w)) = e w.val := by
  rw [← e.symm_apply_eq, ← cohomologyZeroEquivKerPi_apply hUV e a p hu hv hi,
    LinearEquiv.apply_symm_apply]

variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))
    [DecidablePred p]
variable (su : Surjective (LinearMap.pi fun i : Subtype p ↦ a i.val))
    (sv : Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ a i.val))

/-- Lifting on each open identifies the simultaneous obstruction with first
cohomology. The principal parts may have arbitrary target modules. -/
def cokernelPiEquivCohomologyOne :
    ((∀ i, P i) ⧸ range D) ≃ₗ[R] Cohomology M 1 :=
  (LinearEquiv.ofBijective (cohomologyOneToCokernelPi hUV e a p hu hv hδ)
    ⟨injective_cohomologyOneToCokernelPi hUV e a p hu hv hδ,
      (surjective_cohomologyOneToCokernelPi_iff hUV e a p hu hv hδ).mpr ⟨su, sv⟩⟩).symm

local notation "E₁" => cokernelPiEquivCohomologyOne hUV e a p hu hv hδ su sv

@[simp] theorem cokernelPiEquivCohomologyOne_symm_apply (x : Cohomology M 1) :
    (E₁).symm x = cohomologyOneToCokernelPi hUV e a p hu hv hδ x := by
  rw [cokernelPiEquivCohomologyOne, LinearEquiv.symm_symm]
  rfl

/-- The class of prescribed principal parts is the boundary of the
difference between any two lifts, in second-minus-first order. -/
theorem cokernelPiEquivCohomologyOne_mk (w z : W) (y : ∀ i, P i)
    (hw : ∀ i, p i → a i w = y i) (hz : ∀ i, ¬p i → a i z = y i) :
    (E₁) (Submodule.Quotient.mk y) = mayerVietorisBoundaryLinear M U V hUV (e (z - w)) := by
  rw [← LinearEquiv.eq_symm_apply, cokernelPiEquivCohomologyOne_symm_apply,
    cohomologyOneToCokernelPi_boundary, LinearEquiv.symm_apply_apply,
    toCokernelPi_sub_eq_mk a p w z y hw hz]

omit [DecidablePred p] in
include hUV hu hv hδ in
/-- Simultaneous approximation is equivalent to approximation within each
group and vanishing of the first cohomology. -/
theorem surjective_pi_iff_cohomologyOne :
    Surjective D ↔ Surjective F ∧ Surjective G ∧ Subsingleton (Cohomology M 1) := by
  classical
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    obtain ⟨sf, sg⟩ := (surjective_cohomologyOneToCokernelPi_iff hUV e a p hu hv hδ).mp
      (fun x ↦ ⟨0, Subsingleton.elim _ x⟩)
    exact ⟨sf, sg, (injective_cohomologyOneToCokernelPi hUV e a p hu hv hδ).subsingleton⟩
  · rintro ⟨sf, sg, _⟩
    exact (cokernelPiEquivCohomologyOne hUV e a p hu hv hδ sf sg).injective.subsingleton

end TauCeti.AlgebraicGeometry
