/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.FlatBaseChange
import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Proper
import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback.Basic

/-! # Base change for graph lines over locally Noetherian schemes -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace CategoryTheory.IsPullback

/-- For a perfect complex on a proper family, the graph locus commutes
with base change when either map to the base is flat. Only the original
base has to be locally Noetherian. -/
theorem derivedGraphLineLocus_derivedPullback_of_isProper
    {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    [IsProper f] [IsLocallyNoetherian S]
    (H : IsPullback p q f g) (n : ℤ) {K : DerivedCategory X.Modules}
    (h : Flat f ∨ Flat g) (hK : isPerfect X K) :
    q.derivedGraphLineLocus n (Core.mk (p.derivedPullback.obj K)) =
      g ⁻¹ᵁ f.derivedGraphLineLocus n (Core.mk K) := by
  have hc := DQCoh.of_isPerfect hK
  refine le_antisymm ?_ (H.preimage_derivedGraphLineLocus_le_of_flat n h hc)
  intro t ht
  have ha := H.mem_affineNeighborhoodLocus_of_mem_derivedGraphLineLocus_derivedPullback n hK
    (f.isClosedMap.domRestrict (isClosed_cohomologySupport hK)) ht
  rw [q.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _
    (p.derivedPullback_mem_DQCoh hc)] at ht
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n _ hc]
  refine ⟨ha, ?_⟩
  change t ∈ g ⁻¹ᵁ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1
  rw [← f.singleVectorBundleLocus_derivedPullback_totalDirectImage n 1 hK g]
  exact (H.mem_singleVectorBundleLocus_totalDirectImage_derivedPullback_iff n 1 h hc ha).mp ht.2

end CategoryTheory.IsPullback
