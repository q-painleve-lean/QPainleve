/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Point
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Proper

/-! # The graph locus of a proper flat family via its derived fibres -/

public section

open CategoryTheory MonoidalCategory DerivedCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u v w v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) [IsProper f] [Flat f] [IsLocallyNoetherian S]
    (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)

include hK

/-- The open graph locus of a proper flat family consists of exactly
those points where the fibre is a shifted rational point sheaf. -/
theorem mem_derivedGraphLineLocus_iff_exists_section_fiber_of_isProper
    (s : S) [HasDerivedCategory.{v'} (f.fiber s).Modules] :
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

end AlgebraicGeometry.Scheme.Hom
