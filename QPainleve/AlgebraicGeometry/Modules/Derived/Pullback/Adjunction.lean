/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Complex
public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.Algebra.Homology.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-! # Derived pullback is left adjoint to total direct image -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local notation "W" => HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The pullback-direct image adjunction on unbounded derived categories. -/
def derivedPullbackAdj : f.derivedPullback ⊣ f.totalDirectImage := by
  have : (f.derivedPullback ⋙ f.totalDirectImage).IsLeftDerivedFunctor
      ((associator _ _ _).inv ≫ whiskerRight f.derivedPullbackCounit f.totalDirectImage) W :=
    f.derives_pullback.isLeftDerivedFunctor_comp f.derivedPullbackCounit f.totalDirectImage
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex (.up ℤ)).derived W
    (HomologicalComplex.quasiIso X.Modules (.up ℤ)) f.derivedPullbackCounit
    (Scheme.Modules.pushforward f).rightDerivedFunctorUnit

instance : f.derivedPullback.IsLeftAdjoint := f.derivedPullbackAdj.isLeftAdjoint

instance : f.derivedPullback.CommShift ℤ :=
  f.derivedPullbackAdj.leftAdjointCommShift ℤ

instance : f.derivedPullbackAdj.CommShift ℤ :=
  f.derivedPullbackAdj.commShift_of_rightAdjoint ℤ

instance : f.derivedPullback.IsTriangulated :=
  f.derivedPullbackAdj.isTriangulated_leftAdjoint

local notation "G" => Scheme.Modules.pushforward f
local notation "P" => Scheme.Modules.pullback f
local notation "a" => Scheme.Modules.pullbackPushforwardAdjunction f

/-- On complex models the derived unit agrees with the termwise unit after
the left and right comparison maps. -/
@[reassoc (attr := simp)]
theorem derivedPullbackAdj_unit_app_comp (K : CochainComplex Y.Modules ℤ) :
    f.derivedPullbackAdj.unit.app (Q.obj K) ≫
      f.totalDirectImage.map (f.derivedPullbackCounit.app K) =
    Q.map (((a).mapHomologicalComplex (.up ℤ)).unit.app K) ≫
      (G).rightDerivedFunctorUnit.app (((P).mapHomologicalComplex (.up ℤ)).obj K) := by
  simp [derivedPullbackAdj]

/-- Compatibility of the derived counit with the ordinary counit. -/
@[reassoc (attr := simp)]
theorem map_comp_derivedPullbackAdj_counit_app (K : CochainComplex X.Modules ℤ) :
    f.derivedPullback.map ((G).rightDerivedFunctorUnit.app K) ≫
      f.derivedPullbackAdj.counit.app (Q.obj K) =
    f.derivedPullbackCounit.app (((G).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map (((a).mapHomologicalComplex (.up ℤ)).counit.app K) := by
  simp [derivedPullbackAdj]

end AlgebraicGeometry.Scheme.Hom
