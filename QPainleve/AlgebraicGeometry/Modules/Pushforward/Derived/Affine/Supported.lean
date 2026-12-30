/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.Cartesian
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Pullback
public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Basic
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Supported
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction.Basic

/-! # Local derived base change on an affine neighbourhood of the support

The family can be non-affine. Near a base point admitting a relative affine
chart for the closed support, excision for both direct images reduces base
change to a square of affine schemes.
-/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w' a

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    (H : IsPullback p q f g) {K : DerivedCategory X.Modules}

include H

/-- On affine charts containing the support over the base open, derived base
change holds if either of the two restricted maps to the base is flat. Only
the restriction to the chart needs quasi-coherent cohomology. -/
theorem nonempty_iso_derivedRestrict_totalDirectImage_derivedPullback_of_isAffineOpen
    {U : S.Opens} {W : X.Opens} {V : T.Opens} [HasDerivedCategory.{a} V.toScheme.Modules]
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (e : W ≤ f ⁻¹ᵁ U) (d : V ≤ g ⁻¹ᵁ U)
    (h : Flat (f.resLE U W e) ∨ Flat (g.resLE U V d))
    (hs : f ⁻¹' (U : Set S) ∩ closure (cohomologySupport K) ⊆ W)
    (hK : letI := HasDerivedCategory.standard W.toScheme.Modules
      DQCoh W.toScheme (W.ι.derivedRestrict.obj K)) :
    Nonempty (V.ι.derivedRestrict.obj (q.totalDirectImage.obj (p.derivedPullback.obj K)) ≅
      V.ι.derivedRestrict.obj (g.derivedPullback.obj (f.totalDirectImage.obj K))) := by
  let Z := p ⁻¹ᵁ W ⊓ q ⁻¹ᵁ V
  have ep : Z ≤ p ⁻¹ᵁ W := inf_le_left
  have eq : Z ≤ q ⁻¹ᵁ V := inf_le_right
  have ht : q ⁻¹' (V : Set T) ∩ closure (cohomologySupport (p.derivedPullback.obj K)) ⊆ Z :=
    fun _ hy ↦ ⟨hs ⟨H.toCommSq.preimage_le_preimage_of_le d hy.1,
      p.closure_cohomologySupport_derivedPullback_subset K hy.2⟩, hy.1⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard W.toScheme.Modules
  let := HasDerivedCategory.standard Z.toScheme.Modules
  have : IsAffine U.toScheme := hU
  have : IsAffine W.toScheme := hW
  have : IsAffine V.toScheme := hV
  have H' := Scheme.Hom.isPullback_resLE H d e (show Z = p ⁻¹ᵁ W ⊓ q ⁻¹ᵁ V from rfl)
  obtain ⟨a⟩ := H'.nonempty_iso_totalDirectImage_derivedPullback_of_isAffine h
  obtain ⟨b⟩ := f.nonempty_iso_derivedRestrict_totalDirectImage_resLE e hs
  obtain ⟨c⟩ := q.nonempty_iso_derivedRestrict_totalDirectImage_resLE eq ht
  let i := (CommSq.mk (p.resLE_comp_ι ep)).flip.derivedPullbackCompDerivedRestrictIso
  let j := (CommSq.mk (g.resLE_comp_ι d)).flip.derivedPullbackCompDerivedRestrictIso
  exact ⟨c ≪≫ (q.resLE V Z eq).totalDirectImage.mapIso (i.app K) ≪≫
    a.symm.app ⟨_, hK⟩ ≪≫ (g.resLE U V d).derivedPullback.mapIso b.symm ≪≫ (j.app _).symm⟩

/-- Local base change for unbounded complexes. The isomorphism can be obtained
on an affine neighbourhood inside any prescribed neighbourhood of the test
point. Neither direct image needs to have perfect cohomology. -/
theorem exists_isAffineOpen_iso_derivedRestrict_totalDirectImage_derivedPullback
    (h : Flat f ∨ Flat g) (hK : DQCoh X K) {t : T}
    (ht : g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K)))
    {B : T.Opens} (htB : t ∈ B) :
    ∃ V : T.Opens, t ∈ V ∧ V ≤ B ∧ IsAffineOpen V ∧
      letI := HasDerivedCategory.standard V.toScheme.Modules
      Nonempty (V.ι.derivedRestrict.obj (q.totalDirectImage.obj (p.derivedPullback.obj K)) ≅
        V.ι.derivedRestrict.obj (g.derivedPullback.obj (f.totalDirectImage.obj K))) := by
  obtain ⟨U, hu, -, hU, W, hW, e, hs⟩ :=
    f.exists_affineOpen_of_mem_affineNeighborhoodLocus ht (TopologicalSpace.Opens.mem_top _)
  obtain ⟨V, hV, hv, d⟩ := exists_isAffineOpen_mem_and_subset
    (show t ∈ B ⊓ g ⁻¹ᵁ U from ⟨htB, hu⟩)
  refine ⟨V, hv, d.trans inf_le_left, hV, ?_⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  have d' : V ≤ g ⁻¹ᵁ U := d.trans inf_le_right
  refine H.nonempty_iso_derivedRestrict_totalDirectImage_derivedPullback_of_isAffineOpen
    hU hW hV e d' ?_ hs ?_
  · rcases h with hf | hg
    · exact .inl inferInstance
    · exact .inr inferInstance
  · let := HasDerivedCategory.standard W.toScheme.Modules
    exact DQCoh.restrict W.ι hK

end CategoryTheory.IsPullback
