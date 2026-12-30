/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Unit
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation
public import QPainleve.CategoryTheory.Triangulated.ExtensionProduct.Adjunction
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-! # Perfect descent and the direct image kernel -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))

include hf h in
/-- An object is pulled back from a perfect complex exactly when its direct image
is perfect and the counit is an isomorphism. -/
theorem map_isPerfect_derivedPullback_iff (K : DerivedCategory X.Modules) :
    (isPerfect Y).map f.derivedPullback K ↔ isPerfect Y (f.totalDirectImage.obj K) ∧
      IsIso (f.derivedPullbackAdj.counit.app K) := by
  rw [f.derivedPullbackAdj.map_eq_inverseImage_inf_isoLocus_counit
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit hf h)]
  exact and_congr_right fun _ ↦ NatTrans.isoLocus_iff _ _

include hf h in
/-- For a perfect complex with perfect direct image, descent is equivalent to left
orthogonality to the perfect part of the direct image kernel. -/
theorem map_isPerfect_derivedPullback_iff_leftOrthogonal
    {K : DerivedCategory X.Modules} (hK : isPerfect X K) :
    (isPerfect Y).map f.derivedPullback K ↔ isPerfect Y (f.totalDirectImage.obj K) ∧
      (isPerfect X ⊓ f.totalDirectImage.kernel).leftOrthogonal K := by
  rw [f.map_isPerfect_derivedPullback_iff hf h]
  refine and_congr_right fun hk ↦ f.derivedPullbackAdj.isIso_counit_app_iff_leftOrthogonal ?_
    (f.isPerfect_le_inverseImage_derivedPullback _ hk) hK
  exact (NatTrans.isoLocus_iff _ _).mp
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit hf h _ hk)

include hf h in
/-- A perfect complex admits a triangle with a perfect pullback followed by a perfect
object killed by direct image exactly when its direct image is perfect. -/
theorem extensionProduct_map_isPerfect_derivedPullback_inf_kernel_eq :
    ((isPerfect Y).map f.derivedPullback).extensionProduct
        (isPerfect X ⊓ f.totalDirectImage.kernel) =
      isPerfect X ⊓ (isPerfect Y).inverseImage f.totalDirectImage :=
  f.derivedPullbackAdj.extensionProduct_map_inf_kernel_eq
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit hf h)
    f.isPerfect_le_inverseImage_derivedPullback

end AlgebraicGeometry.Scheme.Hom
