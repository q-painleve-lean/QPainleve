/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint
import QPainleve.CategoryTheory.Triangulated.ExtensionProduct.Adjunction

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
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))

local notation "B" => ObjectProperty.triangEnvelope (ofObj fun L : InvertibleSheaf Y ↦
  Functor.obj (singleFunctor (Scheme.Modules X) 0)
    (ObjectProperty.FullSubcategory.obj (Functor.obj (InvertibleSheaf.pullback f) L)))

include hH hf h in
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
  have he : Q ⊓ (B).rightOrthogonal = Q ⊓ f.totalDirectImage.kernel := by
    ext K
    exact and_congr_right fun hK ↦
      (f.isZero_totalDirectImage_iff_rightOrthogonal_pullback hH (hR _ hK)).symm
  rw [he, ← f.map_isPerfect_derivedPullback_eq hH hf h]
  rw [← f.map_isPerfect_derivedPullback_eq hH hf h, map_le_iff] at hL
  exact f.derivedPullbackAdj.extensionProduct_map_inf_kernel_eq
    (f.isPerfect_le_isoLocus_derivedPullbackAdj_unit hH hf h) hL

include hH hf h in
/-- On objects with quasi-coherent direct image, the inclusion of the pullback
subcategory admits a right adjoint at exactly those objects with perfect direct image. -/
theorem rightAdjointObjIsDefined_ι_pullback_iff {K : DerivedCategory X.Modules}
    (hK : DQCoh Y (f.totalDirectImage.obj K)) :
    (B).ι.rightAdjointObjIsDefined K ↔ isPerfect Y (f.totalDirectImage.obj K) := by
  let Q := (DQCoh Y).inverseImage f.totalDirectImage
  have hL : (B) ≤ Q := fun V hV ↦
    DQCoh.of_isPerfect ((f.triangEnvelope_pullback_iff hH hf h V).mp hV).1
  have he := f.extensionProduct_pullback_inf_rightOrthogonal_eq hH hf h hL le_rfl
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
