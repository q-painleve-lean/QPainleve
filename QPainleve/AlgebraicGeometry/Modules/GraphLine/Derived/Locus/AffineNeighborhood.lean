/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Recognition
public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Locus
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Locus

/-!
# The relative graph-line open via the direct image and neighbourhoods of the support

Both tests are over the original base. The closure is taken before asking
for a neighbourhood, so excision works for unbounded complexes as well.
-/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) (n : ℤ) (K : DerivedCategory X.Modules)

/-- Exact criterion on a base chart. Quasi-coherence is needed only over
the chart itself. -/
theorem le_derivedGraphLineLocus_iff_affineNeighborhoodLocus_and_singleVectorBundleLocus
    (U : S.Opens) [HasDerivedCategory.{w} (f ⁻¹ᵁ U).toScheme.Modules] :
    U ≤ f.derivedGraphLineLocus n (Core.mk K) ↔
      DQCoh (f ⁻¹ᵁ U).toScheme ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K) ∧
        U ≤ f.affineNeighborhoodLocus (closure (cohomologySupport K)) ∧
        U ≤ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  let := HasDerivedCategory.standard U.toScheme.Modules
  let j := (f ⁻¹ᵁ U).ι
  rw [le_derivedGraphLineLocus_iff, le_affineNeighborhoodLocus_iff,
    le_singleVectorBundleLocus_iff]
  change (f ∣_ U).graphLineProperty.singleCore n (Core.mk (j.derivedRestrict.obj K)) ↔ _
  rw [singleCore_graphLineProperty_iff_hasLocallyAffineNeighborhood,
    cohomologySupport_derivedRestrict,
    ← j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ((isSingleVectorBundle U.toScheme n 1).prop_iff_of_iso
      ((f.restrictTotalDirectImageIso U).app K)).symm

/-- For a complex with quasi-coherent cohomology, the graph open is the
intersection of the locus of affine neighbourhoods of the support closure
and the line-bundle locus of the total direct image. No assumption on the
morphism or on the closedness of the support is needed. -/
theorem derivedGraphLineLocus_eq_inf_singleVectorBundleLocus (hK : DQCoh X K) :
    f.derivedGraphLineLocus n (Core.mk K) =
      f.affineNeighborhoodLocus (closure (cohomologySupport K)) ⊓
        singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  apply eq_of_forall_le_iff
  intro U
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  rw [le_derivedGraphLineLocus_iff_affineNeighborhoodLocus_and_singleVectorBundleLocus,
    and_iff_right (DQCoh.restrict _ hK), le_inf_iff]

/-- On a locally affine neighbourhood of the support, the line test on the
base alone recognizes graph lines. -/
theorem derivedGraphLineLocus_eq_singleVectorBundleLocus (hK : DQCoh X K)
    (ha : f.HasLocallyAffineNeighborhood (closure (cohomologySupport K))) :
    f.derivedGraphLineLocus n (Core.mk K) =
      singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hK,
    (affineNeighborhoodLocus_eq_top_iff _ _).mpr ha, top_inf_eq]

end AlgebraicGeometry.Scheme.Hom
