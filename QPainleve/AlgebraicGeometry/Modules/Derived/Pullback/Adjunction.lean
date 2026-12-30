/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Complex
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-! # Derived pullback is left adjoint to total direct image -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

instance : f.derivedPullback.IsLeftAdjoint :=
  f.derivedPullbackTotalDirectImageAdjunction.isLeftAdjoint

local notation "G" => Scheme.Modules.pushforward f
local notation "P" => Scheme.Modules.pullback f
local notation "a" => Scheme.Modules.pullbackPushforwardAdjunction f

/-- On complex models the derived unit agrees with the termwise unit after
the left and right comparison maps. -/
@[reassoc (attr := simp)]
theorem derivedPullbackTotalDirectImageAdjunction_unit_app_comp (K : CochainComplex Y.Modules ℤ) :
    f.derivedPullbackTotalDirectImageAdjunction.unit.app (Q.obj K) ≫
      f.totalDirectImage.map (f.derivedPullbackComplexCounit.app K) =
    Q.map (((a).mapHomologicalComplex (.up ℤ)).unit.app K) ≫
      (G).rightDerivedFunctorUnit.app (((P).mapHomologicalComplex (.up ℤ)).obj K) := by
  simp only [derivedPullbackComplexCounit_app, rightDerivedFunctorUnit_app,
    mapHomologicalComplexCompQIso_hom_app, mapHomotopyCategoryFactors_inv_app, map_id,
    map_comp, Category.assoc]
  erw [f.derivedPullbackTotalDirectImageAdjunction.unit_naturality_assoc,
    quotientCompQhIso_inv_naturality_assoc]
  erw [f.derivedPullbackTotalDirectImageAdjunction_unit_fac_app_assoc]
  rw [Adjunction.mapHomotopyCategory_unit_app]
  erw [Category.id_comp]
  rfl

/-- Compatibility of the derived counit with the ordinary counit. -/
@[reassoc (attr := simp)]
theorem map_comp_derivedPullbackTotalDirectImageAdjunction_counit_app
    (K : CochainComplex X.Modules ℤ) :
    f.derivedPullback.map ((G).rightDerivedFunctorUnit.app K) ≫
      f.derivedPullbackTotalDirectImageAdjunction.counit.app (Q.obj K) =
    f.derivedPullbackComplexCounit.app (((G).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map (((a).mapHomologicalComplex (.up ℤ)).counit.app K) := by
  simp only [derivedPullbackComplexCounit_app, rightDerivedFunctorUnit_app,
    mapHomologicalComplexCompQIso_hom_app, mapHomotopyCategoryFactors_inv_app, map_id,
    map_comp, Category.assoc]
  erw [f.derivedPullbackTotalDirectImageAdjunction.counit.naturality
    ((quotientCompQhIso X.Modules).hom.app K)]
  erw [f.derivedPullbackTotalDirectImageAdjunction_counit_fac_app_assoc,
    ← quotientCompQhIso_hom_naturality]
  rw [Adjunction.mapHomotopyCategory_counit_app]
  erw [map_id, Category.id_comp]
  rfl

end AlgebraicGeometry.Scheme.Hom
