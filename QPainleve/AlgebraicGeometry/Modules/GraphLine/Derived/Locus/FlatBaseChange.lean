/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.DerivedPullback
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.DirectImage

/-! # The derived graph locus under base change with one flat leg -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    (H : IsPullback p q f g) (n : ℤ) {K : DerivedCategory X.Modules} (h : Flat f ∨ Flat g)

include H h

/-- When either map to the base is flat, graph presentations pull back
for any complex with quasi-coherent cohomology. -/
theorem preimage_derivedGraphLineLocus_le_of_flat (hK : DQCoh X K) :
    g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) ≤
      q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) :=
  fun _ ht ↦ H.mem_derivedGraphLineLocus_derivedPullback_of_mem n hK ht fun hu ↦
    (H.mem_singleVectorBundleLocus_totalDirectImage_derivedPullback_iff n 1 h hK hu).mpr

/-- An exact pointwise test for any complex with quasi-coherent cohomology.
In particular it applies without a closedness hypothesis on the projection. -/
theorem mem_derivedGraphLineLocus_iff_of_flat_of_DQCoh (hK : DQCoh X K) (t : T) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) ∧
        g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)) ∧
        ∃ U : S.Opens, g t ∈ U ∧
          letI := HasDerivedCategory.standard U.toScheme.Modules
          isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) :=
  H.mem_derivedGraphLineLocus_iff_of_singleVectorBundleLocus n hK
    (H.mem_singleVectorBundleLocus_totalDirectImage_derivedPullback_iff n 1 h hK)

variable (hK : isPerfect X K) (hf : IsClosedMap ((cohomologySupport K).domRestrict f))

include hK hf

/-- A graph near a test point descends to a graph near its image precisely
when the original direct image is perfect near that image. No global
comparison of the direct images is assumed. -/
theorem mem_derivedGraphLineLocus_iff_of_flat (t : T) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) ∧
        ∃ U : S.Opens, g t ∈ U ∧
          letI := HasDerivedCategory.standard U.toScheme.Modules
          isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) :=
  (H.mem_derivedGraphLineLocus_iff_of_flat_of_DQCoh n h (DQCoh.of_isPerfect hK) t).trans
    (and_congr_right fun ht ↦ and_iff_right
      (H.mem_affineNeighborhoodLocus_of_mem_derivedGraphLineLocus_derivedPullback n hK hf ht))

/-- Perfection of the direct image need only be tested at the images of
points in the new graph locus. -/
theorem derivedGraphLineLocus_derivedPullback_eq_preimage_iff_of_flat :
    q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) ↔
    ∀ t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)),
      ∃ U : S.Opens, g t ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) := by
  constructor
  · intro he t ht
    rw [he] at ht
    exact ((H.mem_derivedGraphLineLocus_iff_of_flat n h hK hf t).mp ht).2
  · intro he
    refine le_antisymm ?_ (H.preimage_derivedGraphLineLocus_le_of_flat n h (DQCoh.of_isPerfect hK))
    exact fun t ht ↦ (H.mem_derivedGraphLineLocus_iff_of_flat n h hK hf t).mpr ⟨ht, he t ht⟩

/-- A test map along which the original direct image is locally perfect
factors through the open graph locus exactly when the test complex is
a graph line. In a flat family this holds for arbitrary test schemes. -/
theorem range_subset_derivedGraphLineLocus_iff_singleCore_graphLineProperty_of_flat
    (hF : ∀ t : T, ∃ U : S.Opens, g t ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) :
    Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K) ↔
      q.graphLineProperty.singleCore n (Core.mk (p.derivedPullback.obj K)) := by
  rw [← Scheme.Hom.preimage_eq_top_iff_range_subset, ← Scheme.Hom.derivedGraphLineLocus_eq_top_iff,
    (H.derivedGraphLineLocus_derivedPullback_eq_preimage_iff_of_flat n h hK hf).mpr
      (fun t _ ↦ hF t)]

end CategoryTheory.IsPullback
