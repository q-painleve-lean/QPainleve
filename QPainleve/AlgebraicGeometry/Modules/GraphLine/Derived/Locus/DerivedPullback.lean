/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Pullback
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
    hc, cohomologySupport_derivedPullback p hK,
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
/-- Graph presentations pull back wherever the direct image comparison
is available. Neither perfection nor closedness of the supports is needed
for this direction. -/
theorem preimage_derivedGraphLineLocus_le_of_iso
    (hX : DQCoh X K) (hY : DQCoh Y (p.derivedPullback.obj K))
    (e : q.totalDirectImage.obj (p.derivedPullback.obj K) ≅
      g.derivedPullback.obj (f.totalDirectImage.obj K)) :
    g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) ≤
      q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) := by
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hX,
    q.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ hY,
    singleVectorBundleLocus_eq_of_iso _ n 1 e]
  have h : closure (cohomologySupport (p.derivedPullback.obj K)) ⊆
      p ⁻¹' closure (cohomologySupport K) :=
    closure_minimal ((cohomologySupport_derivedPullback_subset p K).trans
      (Set.preimage_mono subset_closure)) (isClosed_closure.preimage p.continuous)
  exact fun _ ht ↦ ⟨q.affineNeighborhoodLocus_antitone h
    (H.preimage_affineNeighborhoodLocus_le _ ht.1),
    preimage_singleVectorBundleLocus_le_derivedPullback n 1 g ht.2⟩

/-- If the total direct image commutes with the given base change, the graph
locus itself commutes with base change. Only the original support must map
closedly. The base morphism need not be open or flat. -/
theorem derivedGraphLineLocus_derivedPullback_of_iso
    (e : q.totalDirectImage.obj (p.derivedPullback.obj K) ≅
      g.derivedPullback.obj (f.totalDirectImage.obj K)) :
    q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) := by
  have hp : isPerfect Y (p.derivedPullback.obj K) :=
    p.isPerfect_le_inverseImage_derivedPullback _ hK
  refine le_antisymm ?_ (H.preimage_derivedGraphLineLocus_le_of_iso n
    (DQCoh.of_isPerfect hK) (DQCoh.of_isPerfect hp) e)
  intro t ht
  apply (H.mem_derivedGraphLineLocus_iff_subsingleton_and_mem_derivedPullback
    n hK hf t (hF t)).mpr
  obtain ⟨y, -, hy, -⟩ :=
    q.exists_singleton_and_isIso_residueFieldMap_of_mem_derivedGraphLineLocus n _ ht
  rw [(isClosed_cohomologySupport hp).closure_eq] at hy
  rw [q.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ (DQCoh.of_isPerfect hp),
    singleVectorBundleLocus_eq_of_iso _ n 1 e] at ht
  exact ⟨hy.symm ▸ Set.subsingleton_singleton, ht.2⟩

end CategoryTheory.IsPullback
