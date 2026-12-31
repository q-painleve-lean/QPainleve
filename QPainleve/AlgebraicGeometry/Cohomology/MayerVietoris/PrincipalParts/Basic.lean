/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.One
public import QPainleve.LinearAlgebra.Quotient.Prod.Partition
import TauCeti.LinearAlgebra.Submodule.Quotient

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
    [DecidablePred p]

include hUV hu hv in
private theorem boundary_eq_zero_iff (w : W) :
    mayerVietorisBoundaryLinear M U V hUV (e w) = 0 ↔ toCokernelPi a p w = 0 := by
  rw [← mem_ker (f := toCokernelPi a p), ker_toCokernelPi]
  refine mayerVietorisBoundaryLinear_eq_zero_iff_mem_sup hUV e ?_ ?_ w
  · intro x
    rw [← hu]
    simp [funext_iff]
  · intro x
    rw [← hv]
    simp [funext_iff]

/-- First cohomology maps to the simultaneous cokernel by taking the
principal parts on the second open of a representative on the overlap. -/
def cohomologyOneToCokernelPi :
    Cohomology M 1 →ₗ[R] ((∀ i, P i) ⧸ range D) :=
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  haveI := isScalarTower_sections R M (U ⊓ V)
  haveI := isScalarTower_cohomology R X M 1
  let δ := (mayerVietorisBoundaryLinear M U V hUV).restrictScalars R ∘ₗ e.toLinearMap
  δ.liftOfSurjective (hδ.comp e.surjective)
    ⟨toCokernelPi a p, fun w hw ↦ (boundary_eq_zero_iff hUV e a p hu hv w).mp hw⟩

local notation "j" => cohomologyOneToCokernelPi hUV e a p hu hv hδ

@[simp] theorem cohomologyOneToCokernelPi_boundary (s : Γ(M, U ⊓ V)) :
    (j) (mayerVietorisBoundaryLinear M U V hUV s) = toCokernelPi a p (e.symm s) := by
  obtain ⟨w, rfl⟩ := e.surjective s
  rw [LinearEquiv.symm_apply_apply, cohomologyOneToCokernelPi]
  exact LinearMap.equivOfSurjective_apply _ _

/-- Detect a cohomology class from its simultaneous principal parts. -/
theorem injective_cohomologyOneToCokernelPi : Injective (j) := by
  rw [← ker_eq_bot, Submodule.eq_bot_iff]
  simp only [mem_ker]
  intro x
  obtain ⟨s, rfl⟩ := hδ x
  obtain ⟨w, rfl⟩ := e.surjective s
  rw [cohomologyOneToCokernelPi_boundary, LinearEquiv.symm_apply_apply]
  exact (boundary_eq_zero_iff hUV e a p hu hv w).mpr

/-- The cokernel of the full diagonal is an extension of the two individual
cokernels by first cohomology. The right map is always surjective. -/
theorem exact_cohomologyOneToCokernelPi_cokernelPiToProd :
    Function.Exact (j) (cokernelPiToProd a p) := by
  rw [LinearMap.exact_iff, (exact_toCokernelPi_cokernelPiToProd a p).linearMap_ker_eq,
    cohomologyOneToCokernelPi]
  exact (LinearMap.range_liftOfSurjective ..).symm

/-- No individual lifting hypothesis is needed to test when cohomology
accounts for the entire simultaneous obstruction. -/
theorem surjective_cohomologyOneToCokernelPi_iff :
    Surjective (j) ↔ Surjective F ∧ Surjective G := by
  rw [surjective_iff_eq_zero_of_exact
    (exact_cohomologyOneToCokernelPi_cokernelPiToProd hUV e a p hu hv hδ),
    ← range_eq_top, ← range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    have hs := surjective_cokernelPiToProd a p
    rw [h] at hs
    have := subsingleton_of_forall_eq 0
      ((hs.forall (p := fun y ↦ y = 0)).mpr fun _ ↦ rfl)
    exact ⟨(Prod.fst_surjective (β := (∀ i : {i // ¬p i}, P i.val) ⧸ range G)).subsingleton,
      (Prod.snd_surjective (α := (∀ i : Subtype p, P i.val) ⧸ range F)).subsingleton⟩
  · rintro ⟨_, _⟩
    exact Subsingleton.elim _ _

end TauCeti.AlgebraicGeometry
