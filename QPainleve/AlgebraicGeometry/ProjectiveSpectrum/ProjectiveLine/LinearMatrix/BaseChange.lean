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

variable {I J} (B : Matrix J I (Fin 2 → R))
    {M : (projectiveLine R).Modules} (g : (⨁ fun _ : J ↦ 𝒪(R)) ⟶ M)
    (w : linearMatrixEquiv R I J B ≫ g = 0)

/-- Scalar extension in the given bases. The map to the last term is
transported along the specified identification, and the entire short
complex is isomorphic to the pullback. -/
theorem exists_iso_map_linearMatrixEquiv
    {N : (projectiveLine A).Modules} (e : (pullback π).obj M ≅ N) :
    ∃ (g' : (⨁ fun _ : J ↦ 𝒪(A)) ⟶ N)
      (w' : linearMatrixEquiv A I J (B.map fun v i ↦ algebraMap R A (v i)) ≫ g' = 0),
      Nonempty (((ShortComplex.mk _ _ w).map (pullback π)) ≅ ShortComplex.mk _ _ w') ∧
        ((pullback π).mapBiproduct (fun _ : J ↦ 𝒪(R)) ≪≫
          biproduct.mapIso fun _ ↦ pullbackObjUnitIso π).hom ≫ g' =
            (pullback π).map g ≫ e.hom := by
  let a := (pullback π).mapBiproduct (fun _ : I ↦ D(R).dual.obj) ≪≫
    biproduct.mapIso fun _ ↦ Scheme.Hom.pullbackDualIsoOfIso π D(R) D(A)
      (pullbackTwistingLineBundleOneIso R A)
  let b := (pullback π).mapBiproduct (fun _ : J ↦ 𝒪(R)) ≪≫
    biproduct.mapIso fun _ ↦ pullbackObjUnitIso π
  let g' := b.inv ≫ (pullback π).map g ≫ e.hom
  have he : b.hom ≫ g' = (pullback π).map g ≫ e.hom := b.hom_inv_id_assoc _
  have h := pullback_map_linearMatrixEquiv_comp R A I J B
  have w' : linearMatrixEquiv A I J (B.map fun v i ↦ algebraMap R A (v i)) ≫ g' = 0 := by
    rw [← cancel_epi a.hom, ← Category.assoc, ← h, Category.assoc, he,
      ← Category.assoc, ← Functor.map_comp, w, Functor.map_zero, Limits.zero_comp,
      Limits.comp_zero]
  exact ⟨g', w', ⟨ShortComplex.isoMk a b e h.symm he⟩, he⟩

end TauCeti.AlgebraicGeometry.projectiveLine
