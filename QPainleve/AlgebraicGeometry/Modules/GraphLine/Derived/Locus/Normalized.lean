/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Presentation
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Proper
import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect

/-! # The open subfunctor of normalized graph presentations -/

public section

open CategoryTheory DerivedCategory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w z

namespace AlgebraicGeometry.Scheme.Hom

variable {X S T : Scheme.{u}} (f : X ⟶ S) (n : ℤ) (V : InvertibleSheaf X)
    (g : T ⟶ S) [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} (Limits.pullback g f).Modules] {K : DerivedCategory X.Modules}

/-- For a separated family with closed support projection, the graph locus represents
normalized presentations after base change. Perfection of the direct image is needed
only near the images of points in the graph locus of the pulled back complex. -/
theorem exists_normalizedDerivedGraph_iff_existsUnique_lift_derivedGraphLineLocus_of_isPerfect
    [IsSeparated f] [HasDerivedCategory.{z} S.Modules] (h : Flat f ∨ Flat g)
    (hK : isPerfect X K) (hf : IsClosedMap ((cohomologySupport K).domRestrict f))
    (hF : ∀ t ∈ (Limits.pullback.fst g f).derivedGraphLineLocus n
        (Core.mk ((Limits.pullback.snd g f).derivedPullback.obj K)),
      ∃ U : S.Opens, g t ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) :
    (∃ (a : Over.mk g ⟶ Over.mk f) (L : InvertibleSheaf T),
      Nonempty ((Limits.pullback.snd g f).derivedPullback.obj K ≅
        (singleFunctor (Limits.pullback g f).Modules n).obj
          ((pushforward (graphSection a)).obj
            (L.obj ⊗ ((InvertibleSheaf.pullback a.left).obj V).dual.obj)))) ↔
    ∃! l : T ⟶ (f.derivedGraphLineLocus n (Core.mk K)).toScheme,
      l ≫ (f.derivedGraphLineLocus n (Core.mk K)).ι = g := by
  let := HasDerivedCategory.standard T.Modules
  refine (singleCore_graphLineProperty_iff_exists_normalized f n V g
    ((Limits.pullback.snd g f).derivedPullback.obj K)).symm.trans ?_
  have H := (IsPullback.of_hasPullback g f).flip
  change (Limits.pullback.fst g f).graphLineProperty.singleCore n
    (Core.mk ((Limits.pullback.snd g f).derivedPullback.obj K)) ↔ _
  rw [← derivedGraphLineLocus_eq_top_iff,
    (H.derivedGraphLineLocus_derivedPullback_eq_preimage_iff_of_flat n h hK hf).mpr hF,
    Scheme.Hom.preimage_eq_top_iff_range_subset]
  exact ((f.derivedGraphLineLocus n (Core.mk K)).existsUnique_lift_iff_range_subset g).symm

/-- On a proper family over a locally Noetherian base the same criterion holds
for every perfect complex. The test scheme need not be Noetherian. -/
theorem exists_normalizedDerivedGraph_iff_existsUnique_lift_derivedGraphLineLocus
    [IsProper f] [IsLocallyNoetherian S] (h : Flat f ∨ Flat g) (hK : isPerfect X K) :
    (∃ (a : Over.mk g ⟶ Over.mk f) (L : InvertibleSheaf T),
      Nonempty ((Limits.pullback.snd g f).derivedPullback.obj K ≅
        (singleFunctor (Limits.pullback g f).Modules n).obj
          ((pushforward (graphSection a)).obj
            (L.obj ⊗ ((InvertibleSheaf.pullback a.left).obj V).dual.obj)))) ↔
    ∃! l : T ⟶ (f.derivedGraphLineLocus n (Core.mk K)).toScheme,
      l ≫ (f.derivedGraphLineLocus n (Core.mk K)).ι = g := by
  let := HasDerivedCategory.standard S.Modules
  let := HasDerivedCategory.standard T.Modules
  have H := (IsPullback.of_hasPullback g f).flip
  have hf := f.isClosedMap.domRestrict (isClosed_cohomologySupport hK)
  exact f.exists_normalizedDerivedGraph_iff_existsUnique_lift_derivedGraphLineLocus_of_isPerfect
    n V g h hK hf ((H.derivedGraphLineLocus_derivedPullback_eq_preimage_iff_of_flat n h hK hf).mp
      (H.derivedGraphLineLocus_derivedPullback_of_isProper n h hK))

end AlgebraicGeometry.Scheme.Hom
