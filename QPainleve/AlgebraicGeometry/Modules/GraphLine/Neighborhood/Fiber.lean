/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Neighborhood.Reconstruction
public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Shrinking
import QPainleve.Topology.Sets.Opens

/-! # Graph-line reconstruction near a fiber with at most one support point -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) {K : DerivedCategory X.Modules}
    (hK : DQCoh X K) (hc : IsClosed (cohomologySupport K))
    (hf : IsClosedMap ((cohomologySupport K).domRestrict f))

include hK hc hf

/-- A direct image line on the original base determines a unique closed
section if the support is closed and maps closedly and injectively to the
base. The inverse direction uses the same prescribed line. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section_of_injOn
    (hi : Set.InjOn f (cohomologySupport K)) (n : ℤ) (L : InvertibleSheaf S) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor S.Modules n).obj L.obj) ↔
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) := by
  apply
   nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section_of_affineNeighborhood
      f hK
  rw [hc.closure_eq]
  exact f.hasLocallyAffineNeighborhood_of_isClosedMap_of_injOn hf hi

/-- Around a single base point one support fiber suffices. There is a
common affine base neighbourhood, as small as prescribed, on which the
test works for every line and every degree. No control of the cardinality
of nearby support fibers is required. -/
theorem exists_affineOpen_nonempty_iso_singleFunctor_iff_existsUnique_closed_section_of_subsingleton
    {s : S} (hi : (f ⁻¹' {s} ∩ cohomologySupport K).Subsingleton)
    {D : S.Opens} (hsD : s ∈ D) :
    ∃ B : S.Opens, s ∈ B ∧ B ≤ D ∧ IsAffineOpen B ∧
      letI := HasDerivedCategory.standard B.toScheme.Modules
      letI := HasDerivedCategory.standard (f ⁻¹ᵁ B).toScheme.Modules
      ∀ (n : ℤ) (L : InvertibleSheaf B.toScheme),
        Nonempty (B.ι.derivedRestrict.obj (f.totalDirectImage.obj K) ≅
          (singleFunctor B.toScheme.Modules n).obj L.obj) ↔
        ∃! t : SplitEpi (f ∣_ B), IsClosedImmersion t.section_ ∧
          Nonempty ((f ⁻¹ᵁ B).ι.derivedRestrict.obj K ≅
            (singleFunctor (f ⁻¹ᵁ B).toScheme.Modules n).obj
              ((pushforward t.section_).obj L.obj)) := by
  obtain ⟨B, hs, hB, hb, V, hv, hV⟩ :=
    f.exists_affineOpen_of_isClosedMap_of_subsingleton hf hi hsD
  refine ⟨B, hs, hB, hb, ?_⟩
  let := HasDerivedCategory.standard B.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ B).toScheme.Modules
  let j := (f ⁻¹ᵁ B).ι
  let T := j.derivedRestrict.obj K
  obtain ⟨(U : (f ⁻¹ᵁ B).toScheme.Opens), hUV, hd⟩ :=
    (TopologicalSpace.Opens.closure_subset_iff_exists_disjoint
      (s := j ⁻¹' cohomologySupport K) V).mp (by
        rw [(hc.preimage j.continuous).closure_eq]
        exact hV)
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard V.toScheme.Modules
  have : IsAffine B.toScheme := hb
  have : IsAffine V.toScheme := hv
  have hz : IsZero (U.ι.derivedRestrict.obj T) := by
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, Scheme.Opens.range_ι]
    unfold T
    rw [cohomologySupport_derivedRestrict]
    exact hd
  intro n L
  exact (Iso.isoCongrLeft ((f.restrictTotalDirectImageIso B).app K)).nonempty_congr.trans
    ((f ∣_ B).nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section
      hUV hz (DQCoh.restrict V.ι (DQCoh.restrict j hK)) n L)

end AlgebraicGeometry.Scheme.Hom
