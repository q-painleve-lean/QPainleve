/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Recognition
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import QPainleve.Topology.Maps.Retraction

/-!
# The support on a test scheme mapping into the graph locus

The section supplied by the graph presentation pulls back as a scheme map.
Only its range is used in the converse, so the criterion makes no assertion
of uniqueness from a topological support alone.
-/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules}

variable {Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H

omit [HasDerivedCategory.{v'} S.Modules] in
/-- Over the graph locus, even the inverse image of the closure of the
support is exactly the range of a closed section on any test scheme. -/
theorem exists_section_of_range_subset_derivedGraphLineLocus
    (hg : Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K)) :
    ∃ t : SplitEpi q, IsClosedImmersion t.section_ ∧
      p ⁻¹' closure (cohomologySupport K) = Set.range t.section_ := by
  let U := f.derivedGraphLineLocus n (Core.mk K)
  obtain ⟨i, hi, hImm, -, he⟩ :=
    f.exists_section_range_of_le_derivedGraphLineLocus n K (U := U) le_rfl
  have hr : Set.range g ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  let a := IsOpenImmersion.lift U.ι g hr
  have ha : a ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hw : (a ≫ i) ≫ f = 𝟙 T ≫ g := by rw [Category.assoc, hi, ha, Category.id_comp]
  let t : SplitEpi q := ⟨H.lift _ _ hw, H.lift_snd _ _ _⟩
  have E : IsPullback a t.section_ i p := by
    refine IsPullback.of_bot ?_ (H.lift_fst _ _ hw).symm H
    rw [t.id, hi]
    simpa only [ha] using IsPullback.of_id_snd_comp_mono a U.ι
  have : IsPreimmersion t.section_ :=
    MorphismProperty.of_isPullback E inferInstance
  have hrange : p ⁻¹' closure (cohomologySupport K) = Set.range t.section_ := by
    rw [Scheme.Pullback.range_snd_of_isPullback E, ← he, Set.preimage_inter]
    apply (Set.inter_eq_right.mpr ?_).symm
    intro y _
    change f (p y) ∈ U
    rw [← Scheme.Hom.comp_apply, H.w]
    exact hg (Set.mem_range_self (q y))
  exact ⟨t, IsClosedImmersion.of_isPreimmersion _ (hrange ▸
    isClosed_closure.preimage p.continuous), hrange⟩

omit [HasDerivedCategory.{v'} S.Modules] in
/-- The topological support maps homeomorphically to every such test scheme. -/
theorem isHomeomorph_domRestrict_of_range_subset_derivedGraphLineLocus
    (hg : Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K)) :
    IsHomeomorph ((p ⁻¹' closure (cohomologySupport K)).domRestrict q) := by
  obtain ⟨t, -, ht⟩ := f.exists_section_of_range_subset_derivedGraphLineLocus n H hg
  rw [ht]
  have h : Function.LeftInverse (⇑q) (⇑t.section_) :=
    fun x ↦ by rw [← Scheme.Hom.comp_apply, t.id]; rfl
  exact h.isHomeomorph_domRestrict_range q.continuous t.section_.continuous

/-- An arbitrary test map lands in the graph locus precisely when the
inverse image of the support closure maps homeomorphically to the test
base and the map lands in the direct image line locus. -/
theorem range_subset_derivedGraphLineLocus_iff_isHomeomorph
    (hK : DQCoh X K) (hf : IsClosedMap ((closure (cohomologySupport K)).domRestrict f)) :
    Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K) ↔
      IsHomeomorph ((p ⁻¹' closure (cohomologySupport K)).domRestrict q) ∧
        Set.range g ⊆ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  constructor
  · intro h
    refine ⟨f.isHomeomorph_domRestrict_of_range_subset_derivedGraphLineLocus n H h, ?_⟩
    rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hK] at h
    exact h.trans Set.inter_subset_right
  · rintro ⟨hi, h⟩ _ ⟨t, rfl⟩
    apply (f.mem_derivedGraphLineLocus_iff_subsingleton_preimage_and_mem_singleVectorBundleLocus
      n H hK hf t).mpr
    refine ⟨?_, h (Set.mem_range_self _)⟩
    intro x hx y hy
    exact Set.injOn_iff_injective.mpr hi.injective hx.2 hy.2
      ((show q x = t from hx.1).trans (Eq.symm hy.1))

/-- On a flat test scheme, the two intrinsic tests can both be made
upstairs if the direct image is perfect near the image of the test map. -/
theorem range_subset_derivedGraphLineLocus_iff_of_flat
    [HasDerivedCategory.{w} T.Modules] [Flat g] (hK : DQCoh X K)
    (hf : IsClosedMap ((closure (cohomologySupport K)).domRestrict f))
    (hF : ∀ t : T, ∃ U : S.Opens, g t ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj (f.totalDirectImage.obj K))) :
    Set.range g ⊆ f.derivedGraphLineLocus n (Core.mk K) ↔
      IsHomeomorph ((p ⁻¹' closure (cohomologySupport K)).domRestrict q) ∧
        isSingleVectorBundle T n 1 ((Scheme.Modules.pullback g).mapDerivedCategory.obj
          (f.totalDirectImage.obj K)) := by
  rw [← range_subset_singleVectorBundleLocus_iff_of_flat n 1 g hF]
  exact f.range_subset_derivedGraphLineLocus_iff_isHomeomorph n H hK hf

end AlgebraicGeometry.Scheme.Hom
