/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Criterion
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Composition
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat
import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation

/-! # The single vector bundle locus under arbitrary derived pullback -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules} (n : ℤ) (r : ℕ) (f : Y ⟶ X)

/-- A local single-bundle presentation pulls back along an arbitrary test map. -/
theorem preimage_singleVectorBundleLocus_le_derivedPullback :
    f ⁻¹ᵁ singleVectorBundleLocus K n r ≤
      singleVectorBundleLocus (f.derivedPullback.obj K) n r := by
  intro y hy
  obtain ⟨⟨U, hyU, hU⟩, hr⟩ :=
    (mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank
      (K := K) n r (f y)).mp hy
  refine (mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank
    n r y).mpr ⟨⟨f ⁻¹ᵁ U, hyU, ?_⟩, fun i ↦ (residueHomologyRank_derivedPullback f y i).trans
      (hr i)⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  let e : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := by simp
  let i : (f ∣_ U).derivedPullback.obj (U.ι.derivedRestrict.obj K) ≅
      (f ⁻¹ᵁ U).ι.derivedRestrict.obj (f.derivedPullback.obj K) :=
    (f ∣_ U).derivedPullback.mapIso
      ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback U.ι)).app K ≪≫
        (U.ι.derivedPullbackIsoOfFlat.app K).symm) ≪≫
    ((f ∣_ U).derivedPullbackComp U.ι).app K ≪≫ e.derivedPullbackCongr.app K ≪≫
    (((f ⁻¹ᵁ U).ι.derivedPullbackComp f).app K).symm ≪≫
    (f ⁻¹ᵁ U).ι.derivedPullbackIsoOfFlat.app _ ≪≫
    ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι)).app _).symm
  exact (isPerfect _).prop_of_iso i ((f ∣_ U).isPerfect_le_inverseImage_derivedPullback _ hU)

/-- At one point only a perfect neighbourhood of its image is needed. -/
theorem mem_singleVectorBundleLocus_derivedPullback_iff (y : Y)
    (hK : ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    y ∈ singleVectorBundleLocus (f.derivedPullback.obj K) n r ↔
      f y ∈ singleVectorBundleLocus K n r := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ preimage_singleVectorBundleLocus_le_derivedPullback n r f hy⟩
  refine (mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank
    n r (f y)).mpr ⟨hK, fun i ↦ ?_⟩
  simpa only [residueHomologyRank_derivedPullback] using
    residueHomologyRank_of_mem_singleVectorBundleLocus hy i

/-- Perfection near the image suffices for the converse. No flatness is required. -/
@[simp] theorem singleVectorBundleLocus_derivedPullback
    (hK : ∀ y : Y, ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    singleVectorBundleLocus (f.derivedPullback.obj K) n r =
      f ⁻¹ᵁ singleVectorBundleLocus K n r := by
  ext y
  exact mem_singleVectorBundleLocus_derivedPullback_iff n r f y (hK y)

/-- A test map lands in the rank locus exactly when the derived pullback is a
vector bundle of that rank concentrated in the specified degree. -/
theorem range_subset_singleVectorBundleLocus_iff
    (hK : ∀ y : Y, ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    Set.range f ⊆ singleVectorBundleLocus K n r ↔
      isSingleVectorBundle Y n r (f.derivedPullback.obj K) := by
  rw [← singleVectorBundleLocus_eq_top_iff, singleVectorBundleLocus_derivedPullback n r f hK,
    Scheme.Hom.preimage_eq_top_iff_range_subset]

variable {f}

/-- Flat pullback preserves bundle presentations locally, for any complex. -/
theorem preimage_singleVectorBundleLocus_le_mapDerivedCategory_pullback
    (f : Y ⟶ X) [Flat f] :
    f ⁻¹ᵁ singleVectorBundleLocus K n r ≤
      singleVectorBundleLocus ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) n r := by
  rw [← singleVectorBundleLocus_eq_of_iso _ n r (f.derivedPullbackIsoOfFlat.app K)]
  exact preimage_singleVectorBundleLocus_le_derivedPullback n r f

/-- Flat pullback commutes with the bundle locus when the complex is perfect
near each point of the image. -/
@[simp] theorem singleVectorBundleLocus_mapDerivedCategory_pullback
    (f : Y ⟶ X) [Flat f]
    (hK : ∀ y : Y, ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    singleVectorBundleLocus ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) n r =
      f ⁻¹ᵁ singleVectorBundleLocus K n r := by
  rw [← singleVectorBundleLocus_eq_of_iso _ n r (f.derivedPullbackIsoOfFlat.app K)]
  exact singleVectorBundleLocus_derivedPullback n r f hK

end AlgebraicGeometry.Scheme.Modules
