/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Basic
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Decomposition.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint

/-! # Decomposition and the partial right adjoint for perfect pullbacks -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v

namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{u} Y.Modules]
    [IsLocallyNoetherian Y] {H : InvertibleSheaf Y} (hH : (LineBundleClass.mk H).IsAmple)
    (h : IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))))

local notation "B" => ObjectProperty.triangEnvelope (ofObj fun L : InvertibleSheaf Y ↦
  Functor.obj (singleFunctor (Scheme.Modules X) 0)
    (ObjectProperty.FullSubcategory.obj (Functor.obj (InvertibleSheaf.pullback f) L)))

include hH h in
/-- In a class closed under extensions and cones containing the perfect pullbacks,
a decomposition into a perfect pullback and its right orthogonal exists precisely
when the direct image is perfect. The direct images in this class must have
quasi-coherent cohomology. -/
theorem extensionProduct_pullback_inf_rightOrthogonal_eq
    {Q : ObjectProperty (DerivedCategory X.Modules)}
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] [Q.IsTriangulatedClosed₃]
    (hL : (B) ≤ Q) (hR : Q ≤ (DQCoh Y).inverseImage f.totalDirectImage) :
    (B).extensionProduct (Q ⊓ (B).rightOrthogonal) =
      Q ⊓ (isPerfect Y).inverseImage f.totalDirectImage := by
  have := hH.compactSpace
  have : IsNoetherian Y := {}
  rw [← f.map_isPerfect_derivedPullback_eq hH h] at hL ⊢
  exact f.extensionProduct_map_isPerfect_derivedPullback_inf_rightOrthogonal_eq h hL hR

include hH h in
/-- On objects with quasi-coherent direct image, the inclusion of the pullback
subcategory admits a right adjoint at exactly those objects with perfect direct image. -/
theorem rightAdjointObjIsDefined_ι_pullback_iff {K : DerivedCategory X.Modules}
    (hK : DQCoh Y (f.totalDirectImage.obj K)) :
    (B).ι.rightAdjointObjIsDefined K ↔ isPerfect Y (f.totalDirectImage.obj K) := by
  have := hH.compactSpace
  have : IsNoetherian Y := {}
  rw [← f.map_isPerfect_derivedPullback_eq hH h]
  exact f.rightAdjointObjIsDefined_ι_map_isPerfect_derivedPullback_iff h hK

end AlgebraicGeometry.Scheme.Hom
