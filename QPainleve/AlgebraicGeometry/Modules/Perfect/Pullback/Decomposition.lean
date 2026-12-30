/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Image
public import QPainleve.CategoryTheory.Triangulated.ExtensionProduct.Adjunction
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Generator.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-! # Perfect triangles with a pullback and a kernel term -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)
    (h : IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))))

/-- The cone of the evaluation map is perfect when the complex and its direct
image are perfect. -/
theorem isPerfect_derivedPullbackAdj_counitCone {K : DerivedCategory X.Modules}
    (hK : isPerfect X K) (hR : isPerfect Y (f.totalDirectImage.obj K)) :
    isPerfect X (f.derivedPullbackAdj.counitCone K) :=
  (isPerfect X).ext_of_isTriangulatedClosed₃ _
    (f.derivedPullbackAdj.exists_distTriang_toCounitCone K).choose_spec
    (f.isPerfect_le_inverseImage_derivedPullback _ hR) hK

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

variable [CompactSpace Y] [QuasiSeparatedSpace Y]

local notation "B" => ObjectProperty.map (isPerfect Y) (Scheme.Hom.derivedPullback f)

/-- On complexes with quasi-coherent direct image, right orthogonality to
perfect pullbacks detects vanishing of the direct image. -/
theorem isZero_totalDirectImage_iff_rightOrthogonal_map_isPerfect
    {K : DerivedCategory X.Modules} (hK : DQCoh Y (f.totalDirectImage.obj K)) :
    IsZero (f.totalDirectImage.obj K) ↔ (B).rightOrthogonal K := by
  rw [f.derivedPullbackAdj.rightOrthogonal_map]
  exact isZero_iff_rightOrthogonal_isPerfect hK

include h in
/-- In a class closed under extensions and cones containing the perfect pullbacks,
a decomposition into a perfect pullback and its right orthogonal exists precisely
when the direct image is perfect. The direct images in this class must have
quasi-coherent cohomology. -/
theorem extensionProduct_map_isPerfect_derivedPullback_inf_rightOrthogonal_eq
    {Q : ObjectProperty (DerivedCategory X.Modules)}
    [Q.IsClosedUnderIsomorphisms] [Q.IsTriangulatedClosed₂] [Q.IsTriangulatedClosed₃]
    (hL : (B) ≤ Q) (hR : Q ≤ (DQCoh Y).inverseImage f.totalDirectImage) :
    (B).extensionProduct (Q ⊓ (B).rightOrthogonal) =
      Q ⊓ (isPerfect Y).inverseImage f.totalDirectImage := by
  have he : Q ⊓ (B).rightOrthogonal = Q ⊓ f.totalDirectImage.kernel := by
    ext K
    exact and_congr_right fun hK ↦
      (f.isZero_totalDirectImage_iff_rightOrthogonal_map_isPerfect (hR _ hK)).symm
  rw [he]
  rw [map_le_iff] at hL
  exact f.derivedPullbackAdj.extensionProduct_map_inf_kernel_eq
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit_iff.mpr h) hL

include h in
/-- On objects with quasi-coherent direct image, the inclusion of the pullback
subcategory admits a right adjoint at exactly those objects with perfect direct image. -/
theorem rightAdjointObjIsDefined_ι_map_isPerfect_derivedPullback_iff {K : DerivedCategory X.Modules}
    (hK : DQCoh Y (f.totalDirectImage.obj K)) :
    (B).ι.rightAdjointObjIsDefined K ↔ isPerfect Y (f.totalDirectImage.obj K) := by
  let Q := (DQCoh Y).inverseImage f.totalDirectImage
  have hL : (B) ≤ Q := fun V hV ↦
    DQCoh.of_isPerfect ((f.map_isPerfect_derivedPullback_iff h V).mp hV).1
  have he := f.extensionProduct_map_isPerfect_derivedPullback_inf_rightOrthogonal_eq h hL le_rfl
  rw [rightAdjointObjIsDefined_ι_eq]
  constructor
  · rintro ⟨V, Z, a, b, δ, hT, hV, hZ⟩
    have hQ : Q Z := Q.ext_of_isTriangulatedClosed₃ _ hT (hL _ hV) hK
    exact (show (Q ⊓ (isPerfect Y).inverseImage f.totalDirectImage) K from by
      rw [← he]
      exact ⟨V, Z, a, b, δ, hT, hV, hQ, hZ⟩).2
  · intro hP
    have hE : ((B).extensionProduct (Q ⊓ (B).rightOrthogonal)) K := he.symm ▸
      (show (Q ⊓ (isPerfect Y).inverseImage f.totalDirectImage) K from ⟨hK, hP⟩)
    exact monotone_extensionProduct_right _ inf_le_right _ hE

end AlgebraicGeometry.Scheme.Hom
