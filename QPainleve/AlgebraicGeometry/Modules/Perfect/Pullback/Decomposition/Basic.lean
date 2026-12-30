/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Unit
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation
public import QPainleve.CategoryTheory.Triangulated.ExtensionProduct.Adjunction

/-! # Perfect triangles with a pullback and a kernel term -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)
    (h : IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))))

include h in
/-- A perfect complex admits a triangle with a perfect pullback followed by a perfect
object killed by direct image exactly when its direct image is perfect. -/
theorem extensionProduct_map_isPerfect_derivedPullback_inf_kernel_eq :
    ((isPerfect Y).map f.derivedPullback).extensionProduct
        (isPerfect X ⊓ f.totalDirectImage.kernel) =
      isPerfect X ⊓ (isPerfect Y).inverseImage f.totalDirectImage :=
  f.derivedPullbackAdj.extensionProduct_map_inf_kernel_eq
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff.mpr h)
    f.isPerfect_le_inverseImage_derivedPullback

end AlgebraicGeometry.Scheme.Hom
