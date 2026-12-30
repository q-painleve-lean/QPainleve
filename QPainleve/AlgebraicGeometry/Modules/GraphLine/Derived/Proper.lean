/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Fiber
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Proper
import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Section
import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect

/-! # Reconstructing sections from point sheaves in proper flat families -/

public section

open CategoryTheory MonoidalCategory DerivedCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

/-- For a proper flat family over a locally Noetherian base regular off the
isomorphism locus, a perfect complex comes from a section and a line bundle
exactly when its tested fibres are shifted structure sheaves of rational points.
The section is unique and the coefficient line is recovered by direct image. -/
theorem existsUnique_section_iff_exists_section_fiber_of_isProper
    {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]
    (hr : ∀ s ∈ f.centre, IsRegularLocalRing (S.presheaf.stalk s))
    (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)
    (Z : Set S) (hZ : ∀ s : S, ∃ z ∈ Z, s ⤳ z)
    [∀ s : Z, HasDerivedCategory (f.fiber s.val).Modules] :
    ((∃ L : InvertibleSheaf S,
        Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor S.Modules n).obj L.obj)) ∧
      ∃! a : SplitEpi f,
        Nonempty (K ≅ a.section_.totalDirectImage.obj (f.totalDirectImage.obj K))) ↔
      ∀ s : Z, ∃ a : SplitEpi (f.fiberToSpecResidueField s.val),
        Nonempty ((f.fiberι s.val).derivedPullback.obj K ≅
          (singleFunctor (f.fiber s.val).Modules n).obj
            ((pushforward a.section_).obj (𝟙_ (Spec (S.residueField s.val)).Modules))) := by
  have hc (a : SplitEpi f) : IsClosedImmersion a.section_ :=
    a.section_.isClosedImmersion_of_comp_eq_id a.id
  have h := f.singleCore_graphLineProperty_iff_existsUnique_essImage_totalDirectImage n K
  simp only [hc, true_and, mem_essImage_totalDirectImage_section_iff] at h
  rw [← h, f.singleCore_graphLineProperty_iff_exists_section_fiber n hK Z hZ,
    and_iff_right (f.isClosedMap.domRestrict (isClosed_cohomologySupport hK)),
    and_iff_right (f.isPerfect_totalDirectImage_of_isProper_of_isRegularLocalRing hr hK)]

end AlgebraicGeometry.Scheme.Hom
