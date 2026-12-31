/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.One
public import QPainleve.LinearAlgebra.Quotient.Prod.Partition

/-! # The obstruction to gluing principal parts on a two-open cover

The maps in each group test extension across the corresponding open.
There is no assumption that arbitrary data in one group can be lifted
simultaneously. First cohomology measures the remaining obstruction
once the data can be lifted separately in each group.
-/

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

variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))

local notation "hF" => (fun w ↦ Iff.trans funext_iff (Iff.trans Subtype.forall (hu w)))
local notation "hG" => (fun w ↦ Iff.trans funext_iff (Iff.trans Subtype.forall (hv w)))
local notation "j₂" => cohomologyOneToCokernelProd (f := F) (g := G) hUV e hF hG hδ

/-- Transport the comparison for the two grouped maps to the simultaneous cokernel. -/
def cohomologyOneToCokernelPi :
    Cohomology M 1 →ₗ[R] ((∀ i, P i) ⧸ range D) :=
  (quotientRangePiEquivSubtypeProd a p).symm.toLinearMap ∘ₗ j₂

local notation "j" => cohomologyOneToCokernelPi hUV e a p hu hv hδ

@[simp] theorem quotientRangePiEquivSubtypeProd_cohomologyOneToCokernelPi (x : Cohomology M 1) :
    quotientRangePiEquivSubtypeProd a p ((j) x) = (j₂) x :=
  (quotientRangePiEquivSubtypeProd a p).apply_symm_apply _

@[simp] theorem cohomologyOneToCokernelPi_boundary (s : Γ(M, U ⊓ V)) :
    (j) (mayerVietorisBoundaryLinear M U V hUV s) = toCokernelPi a p (e.symm s) := by
  apply (quotientRangePiEquivSubtypeProd a p).injective
  rw [quotientRangePiEquivSubtypeProd_cohomologyOneToCokernelPi,
    cohomologyOneToCokernelProd_boundary, quotientRangePiEquivSubtypeProd_toCokernelPi]

/-- Detect a cohomology class from its simultaneous principal parts. -/
theorem injective_cohomologyOneToCokernelPi : Injective (j) :=
  (quotientRangePiEquivSubtypeProd a p).symm.injective.comp
    (injective_cohomologyOneToCokernelProd (f := F) (g := G) hUV e hF hG hδ)

/-- The cokernel of the full diagonal is an extension of the two individual
cokernels by first cohomology. The right map is always surjective. -/
theorem exact_cohomologyOneToCokernelPi_cokernelPiToProd :
    Function.Exact (j) (cokernelPiToProd a p) := by
  refine (Function.Exact.iff_of_ladder_linearEquiv (e₁ := LinearEquiv.refl R _)
    (e₂ := quotientRangePiEquivSubtypeProd a p) (e₃ := LinearEquiv.refl R _)
    (g₁₂ := j₂) (g₂₃ := cokernelProdToProd (F) (G)) ?_ ?_).mp
    (exact_cohomologyOneToCokernelProd_cokernelProdToProd (f := F) (g := G) hUV e hF hG hδ)
  · exact LinearMap.ext fun x ↦
      (quotientRangePiEquivSubtypeProd_cohomologyOneToCokernelPi hUV e a p hu hv hδ x).symm
  · exact LinearMap.ext (cokernelProdToProd_quotientRangePiEquivSubtypeProd a p)

/-- No individual lifting hypothesis is needed to test when cohomology
accounts for the entire simultaneous obstruction. -/
theorem surjective_cohomologyOneToCokernelPi_iff :
    Surjective (j) ↔ Surjective F ∧ Surjective G :=
  (EquivLike.comp_surjective (j₂) (quotientRangePiEquivSubtypeProd a p).symm).trans
    (surjective_cohomologyOneToCokernelProd_iff (f := F) (g := G) hUV e hF hG hδ)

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

theorem cokernelPiEquivCohomologyOne_symm_apply (x : Cohomology M 1) :
    (E₁).symm x = cohomologyOneToCokernelPi hUV e a p hu hv hδ x := by
  rw [cokernelPiEquivCohomologyOne, LinearEquiv.symm_symm]
  rfl

/-- The inverse comparison sends a boundary to its simultaneous principal parts. -/
@[simp] theorem cokernelPiEquivCohomologyOne_symm_boundary (s : Γ(M, U ⊓ V)) :
    (E₁).symm (mayerVietorisBoundaryLinear M U V hUV s) = toCokernelPi a p (e.symm s) := by
  rw [cokernelPiEquivCohomologyOne_symm_apply, cohomologyOneToCokernelPi_boundary]

/-- The class of prescribed principal parts is the boundary of the
difference between any two lifts, in second-minus-first order. -/
theorem cokernelPiEquivCohomologyOne_mk (w z : W) (y : ∀ i, P i)
    (hw : ∀ i, p i → a i w = y i) (hz : ∀ i, ¬p i → a i z = y i) :
    (E₁) (Submodule.Quotient.mk y) = mayerVietorisBoundaryLinear M U V hUV (e (z - w)) := by
  rw [← LinearEquiv.eq_symm_apply, cokernelPiEquivCohomologyOne_symm_boundary,
    LinearEquiv.symm_apply_apply,
    toCokernelPi_sub_eq_mk a p w z y hw hz]

include hUV hu hv hδ in
/-- Simultaneous approximation is equivalent to approximation within each
group and vanishing of the first cohomology. -/
theorem surjective_pi_iff_cohomologyOne :
    Surjective D ↔ Surjective F ∧ Surjective G ∧ Subsingleton (Cohomology M 1) := by
  classical
  have split : (LinearEquiv.piEquivPiSubtypeProd R p P) ∘ (D) = (F).prod (G) :=
    funext fun w ↦ LinearEquiv.piEquivPiSubtypeProd_apply R p P ((D) w)
  rw [← EquivLike.comp_surjective (D) (LinearEquiv.piEquivPiSubtypeProd R p P), split]
  exact surjective_prod_iff_cohomologyOne (f := F) (g := G) hUV e hF hG hδ

end TauCeti.AlgebraicGeometry
