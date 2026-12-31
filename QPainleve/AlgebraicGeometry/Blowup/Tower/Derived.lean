/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Cohomology
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Basic
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Decomposition
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage

/-! # Decomposition along the projection of a regular point tower -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

variable [IsLocallyNoetherian X] [HasDerivedCategory.{u} X.Modules]
    [HasDerivedCategory.{v} Y.Modules] (hT : IsRegularPointTower X T)
    {H : InvertibleSheaf X} (hH : (LineBundleClass.mk H).IsAmple)

local notation "B" => ObjectProperty.triangEnvelope (ofObj fun L : InvertibleSheaf X ↦
  Functor.obj (singleFunctor (Scheme.Modules Y) 0)
    (ObjectProperty.FullSubcategory.obj (Functor.obj (InvertibleSheaf.pullback T.toBase) L)))

include hT hH in
/-- A perfect complex on a regular point tower admits a decomposition into a
pullback and a perfect right orthogonal term exactly when its direct image is perfect. -/
theorem extensionProduct_pullback_toBase_inf_rightOrthogonal_eq :
    (B).extensionProduct (isPerfect Y ⊓ (B).rightOrthogonal) =
      isPerfect Y ⊓ (isPerfect X).inverseImage T.toBase.totalDirectImage := by
  have hu :=
      T.toBase.isIso_derivedPullbackTotalDirectImageAdjunction_unit_app_unit hT.isIso_app_toBase
    hT.isZero_higherDirectImage_toBase
  have := hH.compactSpace
  have : IsNoetherian X := {}
  rw [← T.toBase.map_isPerfect_derivedPullback_eq hH hu]
  exact T.toBase.extensionProduct_map_isPerfect_derivedPullback_inf_rightOrthogonal_eq hu
    ((map_le_iff _ _ _).mpr T.toBase.isPerfect_le_inverseImage_derivedPullback)
    (fun _ hK ↦ T.toBase.totalDirectImage_mem_DQCoh (DQCoh.of_isPerfect hK))

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
