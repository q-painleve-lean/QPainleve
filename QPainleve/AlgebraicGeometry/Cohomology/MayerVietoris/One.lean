/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
import QPainleve.LinearAlgebra.Quotient.Prod.Basic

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

variable (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V))
    (sf : Surjective f) (sg : Surjective g)

/-- Compute first cohomology by taking both principal parts of a
single section on the overlap. Neither restriction needs to be injective. -/
def cokernelProdEquivCohomologyOne :
    ((P × Q) ⧸ range (f.prod g)) ≃ₗ[R] Cohomology M 1 :=
  letI : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (Opposite.op ⊤)).hom.toAlgebra
  haveI := isScalarTower_sections R M (U ⊓ V)
  haveI := isScalarTower_cohomology R X M 1
  let D := range (mayerVietorisSectionsDifferenceLinear M U V)
  f.cokernelProdEquivOfSurjective g sf sg ≪≫ₗ
    Submodule.Quotient.equiv _ (D.restrictScalars R) e (by
      ext s
      rw [Submodule.mem_map_equiv, ← mayerVietorisBoundaryLinear_eq_zero_iff_mem_sup hUV e hf hg,
        LinearEquiv.apply_symm_apply, ← mem_ker, ker_mayerVietorisBoundaryLinear]
      rfl) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R D ≪≫ₗ
    (sectionsQuotientLinearEquivCohomologyOne M U V hUV hU hV).restrictScalars R

@[simp] theorem cokernelProdEquivCohomologyOne_mk (w z : W) :
    cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg (Submodule.Quotient.mk (f w, g z)) =
      mayerVietorisBoundaryLinear M U V hUV (e (z - w)) := by
  rw [cokernelProdEquivCohomologyOne, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, cokernelProdEquivOfSurjective_mk]
  exact sectionsQuotientLinearEquivCohomologyOne_mk M U V hUV hU hV _

@[simp] theorem cokernelProdEquivCohomologyOne_symm_boundary (s : Γ(M, U ⊓ V)) :
    (cokernelProdEquivCohomologyOne hUV e hf hg hU hV sf sg).symm
        (mayerVietorisBoundaryLinear M U V hUV s) = Submodule.Quotient.mk (0, g (e.symm s)) := by
  simp only [cokernelProdEquivCohomologyOne, LinearEquiv.symm_trans_apply]
  erw [sectionsQuotientLinearEquivCohomologyOne_symm_boundary M U V hUV hU hV s]
  exact cokernelProdEquivOfSurjective_symm_mk sf sg (e.symm s)

end TauCeti.AlgebraicGeometry
