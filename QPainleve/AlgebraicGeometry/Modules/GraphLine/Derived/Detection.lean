/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.DerivedPullback

/-! # Jointly surjective tests for graph lines in the derived category -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry.Scheme.Modules

universe u v w v' w' a

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)
    {I : Type a} {Y T : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
    {q : ∀ i, Y i ⟶ T i} {g : ∀ i, T i ⟶ S}
    [∀ i, HasDerivedCategory.{v'} (Y i).Modules] [∀ i, HasDerivedCategory.{w'} (T i).Modules]
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : ∀ s : S, ∃ i, s ∈ Set.range (g i))

include hK H hg

/-- A perfect complex is a graph line exactly when its support maps closedly,
its total direct image is perfect, and every test sees an injective support
projection and a single line bundle. No base change comparison is needed. -/
theorem singleCore_graphLineProperty_iff_of_jointlySurjective :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      IsClosedMap ((cohomologySupport K).domRestrict f) ∧
      isPerfect S (f.totalDirectImage.obj K) ∧
      ∀ i, Set.InjOn (q i) (cohomologySupport ((p i).derivedPullback.obj K)) ∧
        isSingleVectorBundle (T i) n 1 ((g i).derivedPullback.obj (f.totalDirectImage.obj K)) := by
  let := HasDerivedCategory.standard (⊤ : S.Opens).toScheme.Modules
  have he (hf : IsClosedMap ((cohomologySupport K).domRestrict f))
      (hF : isPerfect S (f.totalDirectImage.obj K)) (i : I) :=
    (H i).range_subset_derivedGraphLineLocus_iff_injOn_and_isSingleVectorBundle n hK hf
      (fun t ↦ ⟨⊤, TopologicalSpace.Opens.mem_top _, isPerfect_derivedRestrict _ hF⟩)
  constructor
  · intro h
    obtain ⟨-, -, hi, hL⟩ := (f.singleCore_graphLineProperty_iff_isClosedEmbedding n K).mp h
    refine ⟨hi.isClosedMap, hL.isPerfect, fun i ↦ (he hi.isClosedMap hL.isPerfect i).mp ?_⟩
    rw [(f.derivedGraphLineLocus_eq_top_iff n _).mpr h]
    exact Set.subset_univ _
  · rintro ⟨hf, hF, hs⟩
    rw [← derivedGraphLineLocus_eq_top_iff]
    refine top_unique fun s _ ↦ ?_
    obtain ⟨i, hi⟩ := hg s
    exact (he hf hF i).mpr (hs i) hi

/-- When total direct image commutes with the test maps, it suffices to
recognize a graph independently on each test scheme. No compatibility
between chosen presentations is assumed. -/
theorem singleCore_graphLineProperty_iff_of_jointlySurjective_of_iso
    (e : ∀ i, (q i).totalDirectImage.obj ((p i).derivedPullback.obj K) ≅
      (g i).derivedPullback.obj (f.totalDirectImage.obj K)) :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      IsClosedMap ((cohomologySupport K).domRestrict f) ∧
      isPerfect S (f.totalDirectImage.obj K) ∧
      ∀ i, (q i).graphLineProperty.singleCore n (Core.mk ((p i).derivedPullback.obj K)) := by
  rw [f.singleCore_graphLineProperty_iff_of_jointlySurjective n hK H hg]
  refine and_congr_right fun hf ↦ and_congr_right fun hF ↦ forall_congr' fun i ↦ ?_
  let := HasDerivedCategory.standard (⊤ : S.Opens).toScheme.Modules
  have h (t : T i) : ∃ U : S.Opens, g i t ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) :=
    ⟨⊤, TopologicalSpace.Opens.mem_top _, isPerfect_derivedRestrict _ hF⟩
  rw [← (H i).range_subset_derivedGraphLineLocus_iff_injOn_and_isSingleVectorBundle n hK hf h,
    ← derivedGraphLineLocus_eq_top_iff,
    (H i).derivedGraphLineLocus_derivedPullback_of_iso n hK hf h (e i),
    Scheme.Hom.preimage_eq_top_iff_range_subset]

end AlgebraicGeometry.Scheme.Hom
