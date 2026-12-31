/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import QPainleve.LinearAlgebra.Quotient.Prod.Exact
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! # First cohomology from two principal parts maps on the overlap -/

public noncomputable section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} {U V : X.Opens} {W P Q : Type*}
    [AddCommGroup W] [Module R W] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

variable (hUV : U ⊔ V = ⊤) (e : W ≃ₗ[R] Γ(M, U ⊓ V))
    {f : W →ₗ[R] P} {g : W →ₗ[R] Q}
    (hf : ∀ w, f w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ e w ∈ range
      (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V))))

include hUV hf hg in
/-- In coordinates on the overlap, the boundary kills exactly the
sum of the kernels of the two principal parts maps. -/
theorem mayerVietorisBoundaryLinear_eq_zero_iff_mem_sup (w : W) :
    mayerVietorisBoundaryLinear M U V hUV (e w) = 0 ↔ w ∈ ker f ⊔ ker g := by
  rw [← mem_ker, ker_mayerVietorisBoundaryLinear, range_mayerVietorisSectionsDifferenceLinear,
    Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, he⟩
    refine ⟨e.symm x, (hf _).mpr (by simpa using hx), e.symm y, (hg _).mpr (by simpa using hy), ?_⟩
    rw [← map_add, he, LinearEquiv.symm_apply_apply]
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨e x, (hf _).mp hx, e y, (hg _).mp hy, (map_add e x y).symm⟩

variable (hδ : Surjective (mayerVietorisBoundaryLinear M U V hUV))

include hUV hf hg in
private theorem boundary_eq_zero_iff (w : W) :
    mayerVietorisBoundaryLinear M U V hUV (e w) = 0 ↔ toCokernelProd f g w = 0 := by
  rw [← mem_ker (f := toCokernelProd f g), ker_toCokernelProd]
  exact mayerVietorisBoundaryLinear_eq_zero_iff_mem_sup hUV e hf hg w

/-- First cohomology maps to the simultaneous cokernel by taking the
principal parts on the second open of a representative on the overlap. -/
def cohomologyOneToCokernelProd :
    Cohomology M 1 →ₗ[R] ((P × Q) ⧸ range (f.prod g)) :=
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  haveI := isScalarTower_sections R M (U ⊓ V)
  haveI := isScalarTower_cohomology R X M 1
  let δ := (mayerVietorisBoundaryLinear M U V hUV).restrictScalars R ∘ₗ e.toLinearMap
  δ.liftOfSurjective (hδ.comp e.surjective)
    ⟨toCokernelProd f g, fun w hw ↦ (boundary_eq_zero_iff hUV e hf hg w).mp hw⟩

local notation "j" => cohomologyOneToCokernelProd hUV e hf hg hδ

@[simp] theorem cohomologyOneToCokernelProd_boundary (s : Γ(M, U ⊓ V)) :
    (j) (mayerVietorisBoundaryLinear M U V hUV s) = toCokernelProd f g (e.symm s) := by
  obtain ⟨w, rfl⟩ := e.surjective s
  rw [LinearEquiv.symm_apply_apply, cohomologyOneToCokernelProd]
  exact LinearMap.equivOfSurjective_apply _ _

/-- Detect a cohomology class from its simultaneous principal parts. -/
theorem injective_cohomologyOneToCokernelProd : Injective (j) := by
  rw [← ker_eq_bot, Submodule.eq_bot_iff]
  simp only [mem_ker]
  intro x
  obtain ⟨s, rfl⟩ := hδ x
  obtain ⟨w, rfl⟩ := e.surjective s
  rw [cohomologyOneToCokernelProd_boundary, LinearEquiv.symm_apply_apply]
  exact (boundary_eq_zero_iff hUV e hf hg w).mpr

/-- The cokernel of the pair is an extension of the two individual
cokernels by first cohomology. The right map is always surjective. -/
theorem exact_cohomologyOneToCokernelProd_cokernelProdToProd :
    Function.Exact (j) (cokernelProdToProd f g) := by
  rw [LinearMap.exact_iff, (exact_toCokernelProd_cokernelProdToProd f g).linearMap_ker_eq,
    cohomologyOneToCokernelProd]
  exact (LinearMap.range_liftOfSurjective ..).symm

/-- No individual lifting hypothesis is needed to test when cohomology
accounts for the entire simultaneous obstruction. -/
theorem surjective_cohomologyOneToCokernelProd_iff :
    Surjective (j) ↔ Surjective f ∧ Surjective g := by
  rw [surjective_iff_eq_zero_of_exact
    (exact_cohomologyOneToCokernelProd_cokernelProdToProd hUV e hf hg hδ),
    ← range_eq_top, ← range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h
    have hs := surjective_cokernelProdToProd f g
    rw [h] at hs
    have := subsingleton_of_forall_eq 0
      ((hs.forall (p := fun y ↦ y = 0)).mpr fun _ ↦ rfl)
    exact ⟨(Prod.fst_surjective (β := Q ⧸ range g)).subsingleton,
      (Prod.snd_surjective (α := P ⧸ range f)).subsingleton⟩
  · rintro ⟨_, _⟩
    exact Subsingleton.elim _ _

variable (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V))
    (sf : Surjective f) (sg : Surjective g)

/-- Compute first cohomology by taking both principal parts of a
single section on the overlap. Neither restriction needs to be injective. -/
def cokernelProdEquivCohomologyOne :
    ((P × Q) ⧸ range (f.prod g)) ≃ₗ[R] Cohomology M 1 :=
  let h := mayerVietorisBoundaryLinear_surjective M U V hUV hU hV
  (LinearEquiv.ofBijective (cohomologyOneToCokernelProd hUV e hf hg h)
    ⟨injective_cohomologyOneToCokernelProd hUV e hf hg h,
      (surjective_cohomologyOneToCokernelProd_iff hUV e hf hg h).mpr ⟨sf, sg⟩⟩).symm

theorem cokernelProdEquivCohomologyOne_symm_apply (x : Cohomology M 1) :
    (cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg).symm x =
      cohomologyOneToCokernelProd hUV e hf hg
        (mayerVietorisBoundaryLinear_surjective M U V hUV hU hV) x := by
  rw [cokernelProdEquivCohomologyOne, LinearEquiv.symm_symm]
  rfl

@[simp] theorem cokernelProdEquivCohomologyOne_mk (w z : W) :
    cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg (Submodule.Quotient.mk (f w, g z)) =
      mayerVietorisBoundaryLinear M U V hUV (e (z - w)) := by
  rw [← LinearEquiv.eq_symm_apply, cokernelProdEquivCohomologyOne_symm_apply,
    cohomologyOneToCokernelProd_boundary, LinearEquiv.symm_apply_apply, toCokernelProd_sub_eq_mk]

@[simp] theorem cokernelProdEquivCohomologyOne_symm_boundary (s : Γ(M, U ⊓ V)) :
    (cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg).symm
        (mayerVietorisBoundaryLinear M U V hUV s) = Submodule.Quotient.mk (0, g (e.symm s)) := by
  rw [cokernelProdEquivCohomologyOne_symm_apply, cohomologyOneToCokernelProd_boundary,
    toCokernelProd_apply]

end TauCeti.AlgebraicGeometry
