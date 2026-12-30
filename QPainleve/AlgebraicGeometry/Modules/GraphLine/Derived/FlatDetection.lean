/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.FlatBaseChange
import QPainleve.Topology.ClosedPoints

/-! # Recognition of graph lines by families of test schemes -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w' a

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)
    {I : Type a} {Y T : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
    {q : ∀ i, Y i ⟶ T i} {g : ∀ i, T i ⟶ S}
    [∀ i, HasDerivedCategory.{v'} (Y i).Modules] [∀ i, HasDerivedCategory.{w'} (T i).Modules]
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (h : ∀ i, Flat f ∨ Flat (g i))

include hK H h

/-- It suffices that every point of the base specialize to the image of
a test point. For a flat family all test maps are allowed. The local
presentations on the test schemes need not be compatible. -/
theorem singleCore_graphLineProperty_iff_of_specializes_of_flat
    (hg : ∀ s : S, ∃ i, ∃ t : T i, s ⤳ g i t) :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      IsClosedMap ((cohomologySupport K).domRestrict f) ∧
      isPerfect S (f.totalDirectImage.obj K) ∧
      ∀ i, (q i).graphLineProperty.singleCore n (Core.mk ((p i).derivedPullback.obj K)) := by
  constructor
  · intro hG
    obtain ⟨hX, -, hi, hL⟩ := (f.singleCore_graphLineProperty_iff_isClosedEmbedding n K).mp hG
    refine ⟨hi.isClosedMap, hL.isPerfect, fun i ↦ ?_⟩
    rw [← derivedGraphLineLocus_eq_top_iff]
    have he := (H i).preimage_derivedGraphLineLocus_le_of_flat n (h i) hX
    rw [(f.derivedGraphLineLocus_eq_top_iff n _).mpr hG] at he
    exact top_unique he
  · rintro ⟨hf, hF, hs⟩
    rw [← derivedGraphLineLocus_eq_top_iff]
    refine top_unique fun s _ ↦ ?_
    obtain ⟨i, t, ht⟩ := hg s
    apply ht.mem_open (f.derivedGraphLineLocus n (Core.mk K)).isOpen
    let := HasDerivedCategory.standard (⊤ : S.Opens).toScheme.Modules
    exact ((H i).range_subset_derivedGraphLineLocus_iff_singleCore_graphLineProperty_of_flat
      n (h i) hK hf (fun _ ↦ ⟨⊤, TopologicalSpace.Opens.mem_top _,
        isPerfect_derivedRestrict _ hF⟩)).mpr (hs i) (Set.mem_range_self t)

/-- On a quasi-compact base it suffices to hit all closed points.
In particular the test family need not be a cover for any flat topology. -/
theorem singleCore_graphLineProperty_iff_of_closedPoints_of_flat [CompactSpace S]
    (hg : ∀ s : S, IsClosed ({s} : Set S) → ∃ i, s ∈ Set.range (g i)) :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      IsClosedMap ((cohomologySupport K).domRestrict f) ∧
      isPerfect S (f.totalDirectImage.obj K) ∧
      ∀ i, (q i).graphLineProperty.singleCore n (Core.mk ((p i).derivedPullback.obj K)) := by
  apply f.singleCore_graphLineProperty_iff_of_specializes_of_flat n hK H h
  intro s
  obtain ⟨z, -, hsz, hz⟩ := isCompact_univ.exists_specializes_isClosed isClosed_univ
    (Set.mem_univ s)
  obtain ⟨i, t, rfl⟩ := hg z hz
  exact ⟨i, t, hsz⟩

end AlgebraicGeometry.Scheme.Hom
