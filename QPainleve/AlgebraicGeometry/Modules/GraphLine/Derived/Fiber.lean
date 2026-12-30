/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.FlatDetection
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Point
import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Proper

/-! # Recognition of graph lines by derived fibres

In a flat family, test a perfect complex on a fibre by asking whether
it is the structure sheaf of a rational point in a fixed degree. The
support is required to map closedly, but the family need not be proper.
-/

public section

open CategoryTheory MonoidalCategory DerivedCategory AlgebraicGeometry.Scheme.Modules

universe u v w v' w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules} (hK : isPerfect X K)

include hK

/-- At a point of the base, only perfection of the direct image near that
point and a single presentation on the fibre are needed. The scheme of the
fibre can be nonreduced. -/
theorem mem_derivedGraphLineLocus_iff_exists_section_fiber [Flat f]
    (hf : IsClosedMap ((cohomologySupport K).domRestrict f)) (s : S)
    [HasDerivedCategory.{v'} (f.fiber s).Modules] :
    s ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (∃ U : S.Opens, s ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) ∧
      ∃ a : SplitEpi (f.fiberToSpecResidueField s),
        Nonempty ((f.fiberι s).derivedPullback.obj K ≅
          (singleFunctor (f.fiber s).Modules n).obj
            ((pushforward a.section_).obj (𝟙_ (Spec (S.residueField s)).Modules))) := by
  have H : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    .of_hasPullback _ _
  obtain ⟨t⟩ := (inferInstance : Nonempty (Spec (S.residueField s)))
  simpa only [Scheme.fromSpecResidueField_apply] using
    H.mem_derivedGraphLineLocus_iff_exists_section_of_subsingleton n (.inl inferInstance) hK hf t

/-- The open graph locus of a proper flat family consists of exactly
those points where the fibre is a shifted rational point sheaf. -/
theorem mem_derivedGraphLineLocus_iff_exists_section_fiber_of_isProper
    [IsProper f] [Flat f] [IsLocallyNoetherian S] (s : S)
    [HasDerivedCategory.{v'} (f.fiber s).Modules] :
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

/-- The recognition criterion for an arbitrary collection of residue
fibres. It is enough for the chosen points to include one specialization
of each base point. They may, for instance, be just the closed points
of a quasi-compact base. -/
theorem singleCore_graphLineProperty_iff_exists_section_fiber [Flat f]
    (Z : Set S) (hZ : ∀ s : S, ∃ z ∈ Z, s ⤳ z)
    [∀ s : Z, HasDerivedCategory.{v'} (f.fiber s.val).Modules] :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      IsClosedMap ((cohomologySupport K).domRestrict f) ∧
      isPerfect S (f.totalDirectImage.obj K) ∧
      ∀ s : Z, ∃ a : SplitEpi (f.fiberToSpecResidueField s.val),
        Nonempty ((f.fiberι s.val).derivedPullback.obj K ≅
          (singleFunctor (f.fiber s.val).Modules n).obj
            ((pushforward a.section_).obj (𝟙_ (Spec (S.residueField s.val)).Modules))) := by
  let (s : Z) := HasDerivedCategory.standard (Spec (S.residueField s.val)).Modules
  have H (s : Z) : IsPullback (f.fiberι s.val) (f.fiberToSpecResidueField s.val) f
      (S.fromSpecResidueField s.val) := .of_hasPullback _ _
  have hg (x : S) : ∃ s : Z, ∃ t : Spec (S.residueField s.val),
      x ⤳ S.fromSpecResidueField s.val t := by
    obtain ⟨z, hz, hx⟩ := hZ x
    obtain ⟨t⟩ := (inferInstance : Nonempty (Spec (S.residueField z)))
    exact ⟨⟨z, hz⟩, t, by simpa only [Scheme.fromSpecResidueField_apply]⟩
  rw [f.singleCore_graphLineProperty_iff_of_specializes_of_flat n hK H
    (fun _ ↦ Or.inl inferInstance) hg]
  simp only [singleCore_graphLineProperty_iff_exists_section_of_subsingleton]

/-- The point-sheaf fibres form an open subset. It suffices that the
direct image be perfect near those points where the fibre test succeeds. -/
theorem isOpen_setOf_exists_section_fiber [Flat f]
    [∀ s : S, HasDerivedCategory.{v'} (f.fiber s).Modules]
    (hf : IsClosedMap ((cohomologySupport K).domRestrict f))
    (hF : ∀ s : S, (∃ a : SplitEpi (f.fiberToSpecResidueField s),
        Nonempty ((f.fiberι s).derivedPullback.obj K ≅
          (singleFunctor (f.fiber s).Modules n).obj
            ((pushforward a.section_).obj (𝟙_ (Spec (S.residueField s)).Modules)))) →
      ∃ U : S.Opens, s ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) :
    IsOpen {s : S | ∃ a : SplitEpi (f.fiberToSpecResidueField s),
      Nonempty ((f.fiberι s).derivedPullback.obj K ≅
        (singleFunctor (f.fiber s).Modules n).obj
          ((pushforward a.section_).obj (𝟙_ (Spec (S.residueField s)).Modules)))} := by
  convert (f.derivedGraphLineLocus n (Core.mk K)).isOpen using 1
  ext s
  exact ((f.mem_derivedGraphLineLocus_iff_exists_section_fiber n hK hf s).trans
    (and_iff_right_of_imp (hF s))).symm

end AlgebraicGeometry.Scheme.Hom
