/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.Basic
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.One

/-!
# Cohomology of the sum of the two polynomial charts

The two coordinate actions differ, so take their sum in the common module
over the base. The quotient by this sum is first cohomology. It is not
necessary to present either chart as a simultaneous kernel.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

universe u

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)

/-- The chart over the common coefficient ring, forgetting the choice of
polynomial coordinate. -/
def baseChart (i : Fin 2) : Submodule R M :=
  letI := chartPolynomialModule R M i
  letI := isScalarTower_chartPolynomialModule R M i
  (L.chart i).restrictScalars R

@[simp] theorem mem_baseChart (i : Fin 2) {x : M} : x ∈ L.baseChart i ↔ x ∈ L.chart i :=
  by rfl

@[simp] theorem coe_baseChart (i : Fin 2) : (L.baseChart i : Set M) = (L.chart i : Set M) :=
  by rfl

end

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "H" => basicOpen_coord_sup_eq_top R

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

/-- The obstruction to decomposing a Laurent section into the two charts
is its Mayer–Vietoris boundary in the glued bundle. -/
def quotientSupBaseChartEquivCohomologyOne :
    (M ⧸ (L.baseChart 0 ⊔ L.baseChart 1)) ≃ₗ[R] Cohomology E 1 := by
  have := L.bundle.property.2
  have h := quotientSupKerEquivCohomologyOne H L.gluedBaseEquiv.symm
    (f := (L.baseChart 0).mkQ) (g := (L.baseChart 1).mkQ)
    (fun x ↦ by simpa using L.mem_chart_iff_mem_range 0 x)
    (fun x ↦ by simpa using L.mem_chart_iff_mem_range 1 x)
    (projectiveLine.mayerVietorisBoundaryLinear_surjective R E)
  exact (Submodule.quotEquivOfEq _ _ (by rw [Submodule.ker_mkQ, Submodule.ker_mkQ])) ≪≫ₗ h

@[simp] theorem quotientSupBaseChartEquivCohomologyOne_mk (x : M) :
    L.quotientSupBaseChartEquivCohomologyOne (Submodule.Quotient.mk x) =
      mayerVietorisBoundaryLinear E D(0) D(1) H (L.gluedLaurentEquiv.symm x) := by
  simp [quotientSupBaseChartEquivCohomologyOne]

@[simp] theorem quotientSupBaseChartEquivCohomologyOne_symm_boundary (x : Γ(E, U)) :
    L.quotientSupBaseChartEquivCohomologyOne.symm
        (mayerVietorisBoundaryLinear E D(0) D(1) H x) =
      Submodule.Quotient.mk (L.gluedLaurentEquiv x) := by
  rw [LinearEquiv.symm_apply_eq, quotientSupBaseChartEquivCohomologyOne_mk,
    LinearEquiv.symm_apply_apply]

/-- First cohomology vanishes precisely when the two charts span the
Laurent module over the base ring. -/
theorem subsingleton_cohomology_one_iff_sup_baseChart_eq_top :
    Subsingleton (Cohomology E 1) ↔ L.baseChart 0 ⊔ L.baseChart 1 = ⊤ := by
  rw [← L.quotientSupBaseChartEquivCohomologyOne.toEquiv.subsingleton_congr,
    Submodule.Quotient.subsingleton_iff]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
