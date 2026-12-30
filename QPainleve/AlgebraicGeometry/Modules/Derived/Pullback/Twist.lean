/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Twist
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction

/-! # Derived line bundle twists and the pullback adjunction -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Adjunction
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : X ⟶ Y) (L : InvertibleSheaf Y)

local notation "T" => derivedTensorRight L
local notation "U" => derivedTensorRight (Functor.obj (InvertibleSheaf.pullback f) L)

/-- Derived pullback commutes with a line bundle twist. The comparison is the
mate of the projection formula for the total direct image. -/
def derivedPullbackDerivedTensorRightIso :
    (T) ⋙ f.derivedPullback ≅ f.derivedPullback ⋙ (U) :=
  asIso ((mateEquiv f.derivedPullbackAdj f.derivedPullbackAdj).symm
    (f.totalDirectImageDerivedTensorRightIso L).hom)

/-- The pullback and pushforward comparisons intertwine the adjunction unit. -/
@[reassoc]
theorem derivedTensorRight_map_derivedPullbackAdj_unit_app_comp (K : DerivedCategory Y.Modules) :
    (T).map (f.derivedPullbackAdj.unit.app K) ≫
        (f.totalDirectImageDerivedTensorRightIso L).hom.app (f.derivedPullback.obj K) =
      f.derivedPullbackAdj.unit.app ((T).obj K) ≫
        f.totalDirectImage.map ((f.derivedPullbackDerivedTensorRightIso L).hom.app K) :=
  unit_mateEquiv_symm f.derivedPullbackAdj f.derivedPullbackAdj
    (f.totalDirectImageDerivedTensorRightIso L).hom K

/-- The two twist comparisons intertwine the adjunction counit. -/
@[reassoc]
theorem derivedPullback_map_totalDirectImageDerivedTensorRightIso_hom_app_comp_counit
    (K : DerivedCategory X.Modules) :
    f.derivedPullback.map ((f.totalDirectImageDerivedTensorRightIso L).hom.app K) ≫
        f.derivedPullbackAdj.counit.app ((U).obj K) =
      (f.derivedPullbackDerivedTensorRightIso L).hom.app (f.totalDirectImage.obj K) ≫
        (U).map (f.derivedPullbackAdj.counit.app K) :=
  mateEquiv_counit_symm f.derivedPullbackAdj f.derivedPullbackAdj
    (f.totalDirectImageDerivedTensorRightIso L).hom K

/-- A line bundle twist on the base preserves and reflects invertibility of the unit. -/
@[simp]
theorem isIso_derivedPullbackAdj_unit_app_derivedTensorRight_iff (K : DerivedCategory Y.Modules) :
    IsIso (f.derivedPullbackAdj.unit.app ((T).obj K)) ↔
      IsIso (f.derivedPullbackAdj.unit.app K) := by
  rw [← isIso_comp_right_iff _
      (f.totalDirectImage.map ((f.derivedPullbackDerivedTensorRightIso L).hom.app K)),
    ← f.derivedTensorRight_map_derivedPullbackAdj_unit_app_comp,
    isIso_comp_right_iff]
  exact isIso_iff_of_reflects_iso _ (T)

/-- Twisting by a line bundle from the base preserves and reflects invertibility
of the counit. -/
@[simp]
theorem isIso_derivedPullbackAdj_counit_app_derivedTensorRight_iff (K : DerivedCategory X.Modules) :
    IsIso (f.derivedPullbackAdj.counit.app ((U).obj K)) ↔
      IsIso (f.derivedPullbackAdj.counit.app K) := by
  rw [← isIso_comp_left_iff
      (f.derivedPullback.map ((f.totalDirectImageDerivedTensorRightIso L).hom.app K)) _,
    f.derivedPullback_map_totalDirectImageDerivedTensorRightIso_hom_app_comp_counit,
    isIso_comp_left_iff]
  exact isIso_iff_of_reflects_iso _ (U)

/-- The pullback comparison is natural in arbitrary maps of line bundles. -/
@[reassoc]
theorem derivedPullbackDerivedTensorRightIso_hom_naturality_left
    {L M : InvertibleSheaf Y} (φ : L ⟶ M) (K : DerivedCategory Y.Modules) :
    f.derivedPullback.map ((derivedTensorRightMap φ).app K) ≫
        (f.derivedPullbackDerivedTensorRightIso M).hom.app K =
      (f.derivedPullbackDerivedTensorRightIso L).hom.app K ≫
        (derivedTensorRightMap ((InvertibleSheaf.pullback f).map φ)).app
          (f.derivedPullback.obj K) := by
  apply (f.derivedPullbackAdj.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  erw [f.derivedPullbackAdj.unit_naturality_assoc,
    ← f.derivedTensorRight_map_derivedPullbackAdj_unit_app_comp,
    ← f.derivedTensorRight_map_derivedPullbackAdj_unit_app_comp_assoc,
    ← (derivedTensorRightMap φ).naturality_assoc,
    f.totalDirectImageDerivedTensorRightIso_hom_naturality_left]

end AlgebraicGeometry.Scheme.Hom
