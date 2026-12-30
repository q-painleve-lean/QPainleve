/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Agreement with exact flat pullback -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local notation "W" => HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules] [Flat f]

local notation "G" => Scheme.Modules.pullback f

/-- For a flat morphism, the comparison identifies the derived functor with the
existing functor of exact pullback. -/
def derivedPullbackIsoOfFlat : f.derivedPullback ≅ (G).mapDerivedCategory :=
  have : (G).mapDerivedCategory.IsLeftDerivedFunctor (G).mapDerivedCategoryFactors.hom W :=
    isLeftDerivedFunctor_of_inverts W _ (G).mapDerivedCategoryFactors
  leftDerivedUnique _ _ f.derivedPullbackComplexCounit (G).mapDerivedCategoryFactors.hom W

@[reassoc (attr := simp)]
theorem derivedPullbackIsoOfFlat_hom_app_comp (K : CochainComplex Y.Modules ℤ) :
    f.derivedPullbackIsoOfFlat.hom.app (Q.obj K) ≫ (G).mapDerivedCategoryFactors.hom.app K =
      f.derivedPullbackComplexCounit.app K := by
  simp [derivedPullbackIsoOfFlat, leftDerivedUnique, leftDerivedNatIso]

instance isIso_derivedPullbackComplexCounit_app_of_flat (K : CochainComplex Y.Modules ℤ) :
    IsIso (f.derivedPullbackComplexCounit.app K) := by
  rw [← derivedPullbackIsoOfFlat_hom_app_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
