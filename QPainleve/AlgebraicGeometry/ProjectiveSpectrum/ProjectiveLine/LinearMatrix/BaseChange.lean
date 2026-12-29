/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.Twist
public import QPainleve.AlgebraicGeometry.LineBundle.DualComparison
public import QPainleve.CategoryTheory.Limits.Biproduct.Matrix

/-! # Entrywise scalar extension of matrices of linear forms -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

open CategoryTheory.Limits (biproduct)

local notation "D(" T ")" => (twistingLineBundleOne T)
local notation "𝒪(" T ")" => 𝟙_ (Scheme.Modules (projectiveLine T))
local notation "π" => baseChangeProjection R A

/-- The dual line comparison intertwines a linear form with its scalar extension. -/
@[reassoc]
theorem pullback_map_linearFormEquiv_comp (v : Fin 2 → R) :
    (pullback π).map (linearFormEquiv R v) ≫ (pullbackObjUnitIso π).hom =
      (Scheme.Hom.pullbackDualIsoOfIso π D(R) D(A) (pullbackTwistingLineBundleOneIso R A)).hom ≫
        linearFormEquiv A (fun i ↦ algebraMap R A (v i)) := by
  rw [linearFormEquiv_apply, linearFormEquiv_apply]
  exact ((baseChangeProjection R A).pullbackDualIsoOfIso_hom_comp_evaluationEquiv
    D(R) D(A) (pullbackTwistingLineBundleOneIso R A) _ _
      (pullbackTwistingLineBundleOneIso_hom_app_linearSectionEquiv R A v)).symm

variable (I J : Type) [Finite I] [Finite J]

/-- Pulling a matrix of linear forms back along any coefficient extension
applies the ring map to the two coefficients in each entry. -/
@[reassoc]
theorem pullback_map_linearMatrixEquiv_comp (B : Matrix J I (Fin 2 → R)) :
    (pullback π).map (linearMatrixEquiv R I J B) ≫
        ((pullback π).mapBiproduct (fun _ : J ↦ 𝒪(R)) ≪≫
          biproduct.mapIso fun _ ↦ pullbackObjUnitIso π).hom =
      ((pullback π).mapBiproduct (fun _ : I ↦ D(R).dual.obj) ≪≫
        biproduct.mapIso fun _ ↦ Scheme.Hom.pullbackDualIsoOfIso π D(R) D(A)
          (pullbackTwistingLineBundleOneIso R A)).hom ≫
        linearMatrixEquiv A I J (B.map fun v i ↦ algebraMap R A (v i)) := by
  apply ((pullback π).map_comp_mapBiproduct_hom_comp_mapIso_hom_eq_iff _ _ _ _).mpr
  intro i j
  rw [ι_linearMatrixEquiv_π, ι_linearMatrixEquiv_π]
  exact pullback_map_linearFormEquiv_comp R A (B j i)

end TauCeti.AlgebraicGeometry.projectiveLine
