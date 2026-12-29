/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Criterion
import TauCeti.Topology.Compactness.Compact

/-! # Graph-line tests by derived residue ranks -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules}

variable (hK : DQCoh X K)
    (hf : IsClosedMap ((closure (cohomologySupport K)).domRestrict f))
    (hF : isPerfect S (f.totalDirectImage.obj K))
    {Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include hK hf in
/-- Local perfection of the direct image at a single point suffices.
All ranks are taken on the derived residue complex. -/
theorem mem_derivedGraphLineLocus_iff_exists_isPerfect_and_residueHomologyRank (s : S) :
    s ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (f ⁻¹' {s} ∩ closure (cohomologySupport K)).Subsingleton ∧
        (∃ U : S.Opens, s ∈ U ∧
          letI := HasDerivedCategory.standard U.toScheme.Modules
          isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) ∧
        ∀ i, (f.totalDirectImage.obj K).residueHomologyRank s i =
          if i = n then 1 else 0 := by
  rw [f.mem_derivedGraphLineLocus_iff_subsingleton_and_mem_singleVectorBundleLocus n hK hf,
    mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank n 1 s, Nat.cast_one]

include hK hf hF in
/-- For a perfect direct image, a supported fiber of size at most one
and the derived rank test characterize the maximal graph open. -/
theorem mem_derivedGraphLineLocus_iff_subsingleton_and_residueHomologyRank (s : S) :
    s ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (f ⁻¹' {s} ∩ closure (cohomologySupport K)).Subsingleton ∧
        ∀ i, (f.totalDirectImage.obj K).residueHomologyRank s i =
          if i = n then 1 else 0 := by
  rw [f.mem_derivedGraphLineLocus_iff_subsingleton_and_mem_singleVectorBundleLocus n hK hf,
    mem_singleVectorBundleLocus_iff_residueHomologyRank n 1 hF s, Nat.cast_one]

include hK hf H in
/-- The same rank test can count the support after any field extension
or on an arbitrary test scheme above the point. -/
theorem mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_exists_isPerfect_and_rank
    (t : T) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (q ⁻¹' {t} ∩ p ⁻¹' closure (cohomologySupport K)).Subsingleton ∧
        (∃ U : S.Opens, g t ∈ U ∧
          letI := HasDerivedCategory.standard U.toScheme.Modules
          isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) ∧
        ∀ i, (f.totalDirectImage.obj K).residueHomologyRank (g t) i =
          if i = n then 1 else 0 := by
  rw [f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_mem_singleVectorBundleLocus
    n H hK hf, mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank n 1,
    Nat.cast_one]

include hK hf H in
/-- On a quasi-compact test scheme it suffices to check its closed points.
Their images in the original base need not be closed. -/
theorem range_subset_derivedGraphLineLocus_iff_forall_isClosed_singleton_local
    [CompactSpace T] :
    Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K) ↔
      ∀ t : T, IsClosed ({t} : Set T) →
        (q ⁻¹' {t} ∩ p ⁻¹' closure (cohomologySupport K)).Subsingleton ∧
          (∃ U : S.Opens, g t ∈ U ∧
            letI := HasDerivedCategory.standard U.toScheme.Modules
            isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) ∧
          ∀ i, (f.totalDirectImage.obj K).residueHomologyRank (g t) i =
            if i = n then 1 else 0 := by
  simp only [← f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_exists_isPerfect_and_rank
    n hK hf H]
  refine ⟨fun h t _ ↦ h (Set.mem_range_self t), fun h ↦ ?_⟩
  rw [← Scheme.Hom.preimage_eq_top_iff_range_subset]
  exact top_unique (isCompact_univ.subset_of_isClosed_of_forall_isClosed_singleton
    isClosed_univ (g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K)).isOpen fun t _ ht ↦ h t ht)

include hK hf hF H in
/-- For a perfect direct image only the support and ranks need testing at a lifted point. -/
theorem mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_residueHomologyRank (t : T) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (q ⁻¹' {t} ∩ p ⁻¹' closure (cohomologySupport K)).Subsingleton ∧
        ∀ i, (f.totalDirectImage.obj K).residueHomologyRank (g t) i =
          if i = n then 1 else 0 := by
  rw [f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_exists_isPerfect_and_rank
    n hK hf H t]
  let := HasDerivedCategory.standard (⊤ : S.Opens).toScheme.Modules
  exact and_congr_right fun _ ↦ and_iff_right
    ⟨⊤, TopologicalSpace.Opens.mem_top _, isPerfect_derivedRestrict _ hF⟩

include hK hf hF H in
/-- Global perfection removes the local perfection test at every closed point. -/
theorem range_subset_derivedGraphLineLocus_iff_forall_isClosed_singleton [CompactSpace T] :
    Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K) ↔
      ∀ t : T, IsClosed ({t} : Set T) →
        (q ⁻¹' {t} ∩ p ⁻¹' closure (cohomologySupport K)).Subsingleton ∧
          ∀ i, (f.totalDirectImage.obj K).residueHomologyRank (g t) i =
            if i = n then 1 else 0 := by
  rw [f.range_subset_derivedGraphLineLocus_iff_forall_isClosed_singleton_local n hK hf H]
  simp only [← f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_exists_isPerfect_and_rank
    n hK hf H, f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_residueHomologyRank
      n hK hf hF H]

/-- A global graph criterion on a quasi-compact base. The support
conditions and perfection of the direct image are necessary as well
as sufficient. No perfection of the original complex is assumed. -/
theorem singleCore_graphLineProperty_iff_forall_isClosed_singleton [CompactSpace S] :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      DQCoh X K ∧ IsClosed (cohomologySupport K) ∧
        IsClosedMap ((cohomologySupport K).domRestrict f) ∧
        isPerfect S (f.totalDirectImage.obj K) ∧
        ∀ s : S, IsClosed ({s} : Set S) →
          (f ⁻¹' {s} ∩ cohomologySupport K).Subsingleton ∧
            ∀ i, (f.totalDirectImage.obj K).residueHomologyRank s i =
              if i = n then 1 else 0 := by
  have he (hK : DQCoh X K) (hc : IsClosed (cohomologySupport K))
      (hf : IsClosedMap ((cohomologySupport K).domRestrict f))
      (hF : isPerfect S (f.totalDirectImage.obj K)) :=
    f.range_subset_derivedGraphLineLocus_iff_forall_isClosed_singleton n hK
      (by rwa [hc.closure_eq]) hF (IsPullback.id_horiz f)
  simp only [← Scheme.Hom.preimage_eq_top_iff_range_subset, Scheme.Hom.id_preimage,
    derivedGraphLineLocus_eq_top_iff] at he
  constructor
  · intro h
    obtain ⟨hK, hc, hi, hL⟩ := (f.singleCore_graphLineProperty_iff_isClosedEmbedding n K).mp h
    have hF := isSingleVectorBundle.isPerfect hL
    refine ⟨hK, hc, hi.isClosedMap, hF, ?_⟩
    simpa only [hc.closure_eq, Scheme.Hom.id_base, TopCat.coe_id, Set.preimage_id, id_eq] using
      (he hK hc hi.isClosedMap hF).mp h
  · rintro ⟨hK, hc, hf, hF, h⟩
    apply (he hK hc hf hF).mpr
    simpa only [hc.closure_eq, Scheme.Hom.id_base, TopCat.coe_id, Set.preimage_id, id_eq] using h

end AlgebraicGeometry.Scheme.Hom
