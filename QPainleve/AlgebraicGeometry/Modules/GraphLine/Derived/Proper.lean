/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Point
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Proper
import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Section

/-! # Reconstructing sections from point sheaves in proper flat families -/

public section

open CategoryTheory MonoidalCategory DerivedCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]
    (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)

include hK

/-- The open graph locus of a proper flat family consists of exactly
those points where the fibre is a shifted rational point sheaf. -/
theorem mem_derivedGraphLineLocus_iff_exists_section_fiber_of_isProper
    (s : S) [HasDerivedCategory (f.fiber s).Modules] :
    s ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      ∃ a : SplitEpi (f.fiberToSpecResidueField s),
        Nonempty ((f.fiberι s).derivedPullback.obj K ≅
          (singleFunctor (f.fiber s).Modules n).obj
            ((pushforward a.section_).obj (𝟙_ (Spec (S.residueField s)).Modules))) := by
  let := HasDerivedCategory.standard (Spec (S.residueField s)).Modules
  have H : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    .of_hasPullback _ _
  rw [← singleCore_graphLineProperty_iff_exists_section_of_subsingleton _ n
      (Core.mk ((f.fiberι s).derivedPullback.obj K)),
    ← derivedGraphLineLocus_eq_top_iff,
    H.derivedGraphLineLocus_derivedPullback_of_isProper n (.inl inferInstance) hK,
    Scheme.Hom.preimage_eq_top_iff_range_subset, Set.range_subset_iff]
  simp only [Scheme.fromSpecResidueField_apply, forall_const]
  rfl

/-- For a proper flat family over a locally Noetherian base, a perfect
complex comes from a section and a line bundle exactly when its tested
fibres are shifted structure sheaves of rational points. The section is
unique and the coefficient line is recovered by direct image. -/
theorem existsUnique_section_iff_exists_section_fiber_of_isProper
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
  rw [← h, ← derivedGraphLineLocus_eq_top_iff]
  simp only [← f.mem_derivedGraphLineLocus_iff_exists_section_fiber_of_isProper n hK]
  constructor
  · intro he z
    rw [he]
    trivial
  · intro hz
    refine top_unique fun s _ ↦ ?_
    obtain ⟨z, hmem, hs⟩ := hZ s
    exact hs.mem_open (f.derivedGraphLineLocus n (Core.mk K)).isOpen (hz ⟨z, hmem⟩)

end AlgebraicGeometry.Scheme.Hom
