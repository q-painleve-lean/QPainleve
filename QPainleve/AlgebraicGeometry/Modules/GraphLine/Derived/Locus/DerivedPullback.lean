/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Pullback
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback.Basic
import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Pullback
import QPainleve.AlgebraicGeometry.Modules.Perfect.Pullback.Preservation

/-! # Testing the graph-line locus on arbitrary derived pullbacks

For a cartesian square, test the support of the derived pullback on the
source and the derived pullback of the total direct image on the base.
Only the comparison with the graph locus of the new family requires
information about its own total direct image.
-/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace AlgebraicGeometry.Scheme.Hom

/-- A graph presentation descends at a point in the affine neighbourhood locus
if the line condition transfers to the pulled back direct image and is reflected
by pullback there. -/
theorem mem_derivedGraphLineLocus_of_mem_derivedPullback
    {X S Y T : Scheme.{u}} (f : X ⟶ S) {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    (n : ℤ) {K : DerivedCategory X.Modules}
    (hX : DQCoh X K) {t : T}
    (ht : t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)))
    (ha : g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)))
    (e : t ∈ singleVectorBundleLocus (q.totalDirectImage.obj (p.derivedPullback.obj K)) n 1 →
      t ∈ singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n 1)
    (hr : t ∈ singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n 1 →
      g t ∈ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) := by
  rw [q.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ (p.derivedPullback_mem_DQCoh hX)]
    at ht
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ hX]
  exact ⟨ha, hr (e ht.2)⟩

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    (H : IsPullback p q f g) (n : ℤ) {K : DerivedCategory X.Modules}
    (hK : isPerfect X K) (hf : IsClosedMap ((cohomologySupport K).domRestrict f))
    (hF : ∀ t : T, ∃ U : S.Opens, g t ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)))

include H hK hf

/-- Over any test point the support of the derived pullback must have
at most one point in the fibre, and the pulled back direct image must
be a line in the prescribed degree near that point. -/
theorem mem_derivedGraphLineLocus_iff_subsingleton_and_mem_derivedPullback (t : T)
    (hFt : ∃ U : S.Opens, g t ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (q ⁻¹' {t} ∩ cohomologySupport (p.derivedPullback.obj K)).Subsingleton ∧
      t ∈ singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n 1 := by
  have hc := (isClosed_cohomologySupport hK).closure_eq
  rw [f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_mem_singleVectorBundleLocus
      n H (DQCoh.of_isPerfect hK) (by rwa [hc]),
    hc, p.cohomologySupport_derivedPullback hK,
    mem_singleVectorBundleLocus_derivedPullback_iff n 1 g t hFt]

include hF

/-- A test scheme factors through the graph locus precisely when the
projection is injective on the pulled back support and the pulled back
total direct image is a single line bundle. -/
theorem range_subset_derivedGraphLineLocus_iff_injOn_and_isSingleVectorBundle :
    Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K) ↔
      Set.InjOn q (cohomologySupport (p.derivedPullback.obj K)) ∧
      isSingleVectorBundle T n 1 (g.derivedPullback.obj (f.totalDirectImage.obj K)) := by
  rw [← singleVectorBundleLocus_eq_top_iff, Set.range_subset_iff]
  change (∀ t, g t ∈ f.derivedGraphLineLocus n (Core.mk K)) ↔ _
  simp only [fun t ↦ H.mem_derivedGraphLineLocus_iff_subsingleton_and_mem_derivedPullback
    n hK hf t (hF t), forall_and]
  apply and_congr
  · constructor
    · intro h a ha b hb he
      exact h (q b) ⟨he, ha⟩ ⟨rfl, hb⟩
    · intro h t a ha b hb
      exact h ha.2 hb.2 ((show q a = t from ha.1).trans (show q b = t from hb.1).symm)
  · exact ⟨fun h ↦ top_unique fun t _ ↦ h t, fun h t ↦ by
      rw [h]
      exact TopologicalSpace.Opens.mem_top t⟩

omit hK hf hF in
/-- Pullback preserves graph presentations at a point if the line condition
on the pulled back direct image transfers to the direct image after base change.
It suffices to check this on the affine neighbourhood locus of the support. -/
theorem mem_derivedGraphLineLocus_derivedPullback_of_mem
    (hX : DQCoh X K) {t : T} (ht : g t ∈ f.derivedGraphLineLocus n (Core.mk K))
    (e : g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)) →
      t ∈ singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n 1 →
      t ∈ singleVectorBundleLocus (q.totalDirectImage.obj (p.derivedPullback.obj K)) n 1) :
    t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) := by
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hX] at ht
  rw [q.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ (p.derivedPullback_mem_DQCoh hX)]
  exact ⟨q.affineNeighborhoodLocus_antitone (p.closure_cohomologySupport_derivedPullback_subset K)
    (H.preimage_affineNeighborhoodLocus_le _ ht.1),
    e ht.1 (preimage_singleVectorBundleLocus_le_derivedPullback n 1 g ht.2)⟩

omit hK hf hF in
/-- The comparison of line conditions is needed only on the relative
affine neighbourhood locus. On that open the only additional condition
for descent is perfection of the original direct image near the point. -/
theorem mem_derivedGraphLineLocus_iff_of_singleVectorBundleLocus
    (hX : DQCoh X K) {t : T}
    (e : g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)) →
      (t ∈ singleVectorBundleLocus (q.totalDirectImage.obj (p.derivedPullback.obj K)) n 1 ↔
       t ∈ singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n 1)) :
    g t ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) ∧
        g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)) ∧
        ∃ U : S.Opens, g t ∈ U ∧
          letI := HasDerivedCategory.standard U.toScheme.Modules
          isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K)) := by
  constructor
  · intro ht
    refine ⟨H.mem_derivedGraphLineLocus_derivedPullback_of_mem n hX ht (fun h ↦ (e h).mpr), ?_⟩
    rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ hX] at ht
    exact ⟨ht.1, ((mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank
      n 1 (g t)).mp ht.2).1⟩
  · rintro ⟨ht, ha, hFt⟩
    exact f.mem_derivedGraphLineLocus_of_mem_derivedPullback n hX ht ha (e ha).mp
      (mem_singleVectorBundleLocus_derivedPullback_iff n 1 g t hFt).mp

omit hF [HasDerivedCategory S.Modules] [HasDerivedCategory T.Modules] in
/-- A graph after base change forces the supported fibre downstairs into
an affine chart when the original support maps closedly. -/
theorem mem_affineNeighborhoodLocus_of_mem_derivedGraphLineLocus_derivedPullback {t : T}
    (ht : t ∈ q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K))) :
    g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)) := by
  obtain ⟨y, -, hy, -⟩ :=
    q.exists_singleton_and_isIso_residueFieldMap_of_mem_derivedGraphLineLocus n _ ht
  have hp := p.isPerfect_le_inverseImage_derivedPullback _ hK
  rw [(isClosed_cohomologySupport hp).closure_eq, p.cohomologySupport_derivedPullback hK] at hy
  rw [(isClosed_cohomologySupport hK).closure_eq]
  apply f.mem_affineNeighborhoodLocus_of_subsingleton hf
  have hi := (hy.symm ▸ Set.subsingleton_singleton (a := y)).image p
  rwa [Set.image_inter_preimage, Scheme.image_preimage_eq_of_isPullback H.flip,
    Set.image_singleton] at hi

omit hK hf hF in
/-- Graph presentations pull back wherever the direct image comparison
is available. Neither perfection nor closedness of the supports is needed
for this direction. -/
theorem preimage_derivedGraphLineLocus_le_of_iso
    (hX : DQCoh X K)
    (e : q.totalDirectImage.obj (p.derivedPullback.obj K) ≅
      g.derivedPullback.obj (f.totalDirectImage.obj K)) :
    g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) ≤
      q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) := by
  intro t ht
  apply H.mem_derivedGraphLineLocus_derivedPullback_of_mem n hX ht
  rw [singleVectorBundleLocus_eq_of_iso _ n 1 e]
  exact fun _ ↦ id

/-- If the total direct image commutes with the given base change, the graph
locus itself commutes with base change. Only the original support must map
closedly. The base morphism need not be open or flat. -/
theorem derivedGraphLineLocus_derivedPullback_of_iso
    (e : q.totalDirectImage.obj (p.derivedPullback.obj K) ≅
      g.derivedPullback.obj (f.totalDirectImage.obj K)) :
    q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) := by
  ext t
  have e' := H.mem_derivedGraphLineLocus_iff_of_singleVectorBundleLocus n
    (DQCoh.of_isPerfect hK) (t := t) (fun _ ↦ by rw [singleVectorBundleLocus_eq_of_iso _ n 1 e])
  exact (e'.trans (and_iff_left_of_imp fun ht ↦
    ⟨H.mem_affineNeighborhoodLocus_of_mem_derivedGraphLineLocus_derivedPullback n hK hf ht,
      hF t⟩)).symm

end CategoryTheory.IsPullback
