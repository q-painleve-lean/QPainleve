/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Decomposition
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Higher.Composition

/-! # Decomposition along the projection of a regular point tower -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
open AlgebraicGeometry.Scheme.IdealSheafData
variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

/-- All positive higher direct images of the structure sheaf vanish along a tower
of blowups of regular closed points of local dimension two. -/
theorem isZero_higherDirectImage_toBase [IsLocallyNoetherian X]
    (hT : IsRegularPointTower X T) (q : ℕ) :
    IsZero ((T.toBase.higherDirectImage (q + 1)).obj (𝟙_ Y.Modules)) := by
  induction hT with
  | nil =>
    rw [toBase_nil]
    exact Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom (𝟙 X) _ q
  | @snoc n Y T _ p hp _ hdim ih =>
    have := T.isLocallyNoetherian
    rw [toBase_snoc, Scheme.Hom.isZero_higherDirectImage_comp_unit_iff _
      T.toBase (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
      (isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim)]
    exact ih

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
  refine T.toBase.extensionProduct_pullback_inf_rightOrthogonal_eq hH hT.isIso_app_toBase
    hT.isZero_higherDirectImage_toBase ?_ (fun _ hK ↦
      T.toBase.totalDirectImage_mem_DQCoh (DQCoh.of_isPerfect hK))
  rw [← T.toBase.map_isPerfect_derivedPullback_eq hH hT.isIso_app_toBase
    hT.isZero_higherDirectImage_toBase, map_le_iff]
  exact T.toBase.isPerfect_le_inverseImage_derivedPullback hH

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
