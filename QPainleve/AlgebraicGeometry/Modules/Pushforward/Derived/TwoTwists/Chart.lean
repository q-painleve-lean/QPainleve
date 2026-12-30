/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.OpenBaseChange
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.TwoTwists.Basic

/-! # The two-twist test on a chart over the base -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w w' w''

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

variable {U : Y.Opens} [HasDerivedCategory.{w''} U.toScheme.Modules]
  {Z : Scheme.{u}} [HasDerivedCategory.{w'} Z.Modules] {j : Z ⟶ X} [IsOpenImmersion j]
  {g : Z ⟶ U.toScheme} (h : IsPullback g j U.ι f)
  {L : InvertibleSheaf X} {M : InvertibleSheaf Z} (e : L.obj.restrict j ≅ M.obj)

include h e

/-- If the two direct images vanish on an open of the base, the complex vanishes
on its preimage provided it has quasi-coherent cohomology there and the line
bundle admits a section as in the two-twist test. -/
theorem isZero_derivedRestrict_preimage_of_isZero_totalDirectImage_and_twist
    [HasDerivedCategory.{w} (f ⁻¹ᵁ U).toScheme.Modules]
    (s : Γ(M.obj, ⊤)) {V : Z.Opens} (hV : M.obj.nonvanishingLocus s ⊔ V = ⊤)
    [IsAffineHom ((M.obj.nonvanishingLocus s).ι ≫ g)] [IsAffineHom (V.ι ≫ g)]
    {K : DerivedCategory X.Modules} (hK : DQCoh Z (j.derivedRestrict.obj K))
    (h₀ : IsZero (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)))
    (h₁ : IsZero (U.ι.derivedRestrict.obj
      (f.totalDirectImage.obj ((derivedTensorRight L).obj K)))) :
    IsZero ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K) := by
  have a := f.restrictTotalDirectImageIsoOfIsPullback h
  have b := (derivedTensorRightRestrictIso j (L := L) (M := M) e).app K
  rw [f.isZero_derivedRestrict_preimage_iff_of_isPullback h,
    g.isZero_iff_isZero_totalDirectImage_and_twist M s hV hK]
  exact ⟨(a.app K).isZero_iff.mp h₀,
    (g.totalDirectImage.mapIso b).isZero_iff.mp
      ((a.app _).isZero_iff.mp h₁)⟩

/-- On an affine base chart, a cover by two affine nonvanishing loci
suffices to apply the two-twist test. -/
theorem isZero_derivedRestrict_preimage_of_affine_cover
    [HasDerivedCategory.{w} (f ⁻¹ᵁ U).toScheme.Modules] (hU : IsAffineOpen U)
    (hc : ∃ s t : Γ(M.obj, ⊤), IsAffineOpen (M.obj.nonvanishingLocus s) ∧
      IsAffineOpen (M.obj.nonvanishingLocus t) ∧
      M.obj.nonvanishingLocus s ⊔ M.obj.nonvanishingLocus t = ⊤)
    {K : DerivedCategory X.Modules} (hK : DQCoh Z (j.derivedRestrict.obj K))
    (h₀ : IsZero (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)))
    (h₁ : IsZero (U.ι.derivedRestrict.obj
      (f.totalDirectImage.obj ((derivedTensorRight L).obj K)))) :
    IsZero ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K) := by
  obtain ⟨s, t, hs, ht, hst⟩ := hc
  have : IsAffine U.toScheme := hU
  have : IsAffine (M.obj.nonvanishingLocus s).toScheme := hs
  have : IsAffine (M.obj.nonvanishingLocus t).toScheme := ht
  have : IsAffineHom ((M.obj.nonvanishingLocus s).ι ≫ g) := isAffineHom_of_isAffine _
  have : IsAffineHom ((M.obj.nonvanishingLocus t).ι ≫ g) := isAffineHom_of_isAffine _
  exact f.isZero_derivedRestrict_preimage_of_isZero_totalDirectImage_and_twist h e s hst hK h₀ h₁

end AlgebraicGeometry.Scheme.Hom
