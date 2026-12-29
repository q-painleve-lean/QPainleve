/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Basic
import QPainleve.Topology.Maps.KernImage
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Affine charts around a set with small fibers -/

public section

open CategoryTheory Filter
open scoped Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) {Z : Set X}

/-- Simultaneous affine shrinking. Given an affine chart over an affine
neighborhood of `s` containing the whole fiber support, shrink the base
to a principal open. Its inverse image inside the chart remains affine
and contains all the support over the smaller base. -/
theorem exists_basicOpen_of_eventually_preimage_inter_subset
    {s : S} {V : S.Opens} (hV : IsAffineOpen V) (hs : s ∈ V)
    {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V)
    (hsU : ∀ᶠ t in 𝓝 s, f ⁻¹' {t} ∩ Z ⊆ U) :
    ∃ r : Γ(S, V), s ∈ S.basicOpen r ∧ IsAffineOpen (U ⊓ f ⁻¹ᵁ S.basicOpen r) ∧
      f ⁻¹' (S.basicOpen r : Set S) ∩ Z ⊆ U ⊓ f ⁻¹ᵁ S.basicOpen r := by
  obtain ⟨W, hW, ho, hsW⟩ := mem_nhds_iff.mp hsU
  obtain ⟨r, hr, hsr⟩ := hV.exists_basicOpen_le (V := ⟨W, ho⟩) ⟨s, hsW⟩ hs
  refine ⟨r, hsr, ?_, ?_⟩
  · rw [← Scheme.basicOpen_appLE f U V hUV]
    exact hU.basicOpen _
  · intro x hx
    exact ⟨hW (hr hx.1) ⟨rfl, hx.2⟩, hx.1⟩

/-- Shrink an affine base chart so that the specified set is contained
in a relatively affine open of the inverse image. -/
theorem exists_affineOpen_of_eventually_preimage_inter_subset
    {s : S} {B : S.Opens} (hb : IsAffineOpen B) (hs : s ∈ B)
    {W : X.Opens} (hw : IsAffineOpen W) (hle : W ≤ f ⁻¹ᵁ B)
    (ho : ∀ᶠ t in 𝓝 s, f ⁻¹' {t} ∩ Z ⊆ W) :
    ∃ A : S.Opens, s ∈ A ∧ A ≤ B ∧ IsAffineOpen A ∧
      ∃ V : (f ⁻¹ᵁ A).toScheme.Opens, IsAffineOpen V ∧ (f ⁻¹ᵁ A).ι ⁻¹' Z ⊆ V := by
  obtain ⟨r, hr, ha, hz⟩ := f.exists_basicOpen_of_eventually_preimage_inter_subset
    hb hs hw hle ho
  let A := S.basicOpen r
  exact ⟨A, hr, S.basicOpen_le r, hb.basicOpen r, (f ⁻¹ᵁ A).ι ⁻¹ᵁ W,
    ((f ⁻¹ᵁ A).isAffineOpen_ι_preimage_iff W).mpr ha, fun x hx ↦ (hz ⟨x.property, hx⟩).1⟩

/-- For a closed map on the supported set, a single affine chart containing
the supported fiber suffices. The resulting neighbourhood can be taken
inside any prescribed open of the base. -/
theorem mem_affineNeighborhoodLocus_iff_of_isClosedMap
    (hc : IsClosedMap (Z.domRestrict f)) {s : S} :
    s ∈ f.affineNeighborhoodLocus Z ↔
      ∃ B : S.Opens, s ∈ B ∧ IsAffineOpen B ∧ ∃ W : X.Opens,
        IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ B ∧ f ⁻¹' {s} ∩ Z ⊆ W := by
  constructor
  · intro h
    obtain ⟨B, hs, -, hb, W, hw, hle, hz⟩ :=
      f.exists_affineOpen_of_mem_affineNeighborhoodLocus h (TopologicalSpace.Opens.mem_top _)
    exact ⟨B, hs, hb, W, hw, hle,
      fun x hx ↦ hz ⟨(show f x ∈ B by rwa [show f x = s from hx.1]), hx.2⟩⟩
  rintro ⟨B, hs, hb, W, hw, hle, hz⟩
  obtain ⟨A, ha, -, hA, V, hv, hV⟩ := f.exists_affineOpen_of_eventually_preimage_inter_subset
    hb hs hw hle (Z := Z) (by
      exact (IsClosedMap.isOpen_setOf_preimage_singleton_inter_subset
        (f := f) (i := Subtype.val) hc (Subtype.range_coe (s := Z))
        (W.isOpen.preimage continuous_subtypeVal)).mem_nhds hz)
  have : IsAffine A.toScheme := hA
  have : IsAffine V.toScheme := hv
  exact (f.mem_affineNeighborhoodLocus_iff Z).mpr ⟨A, ha, V, isAffineHom_of_isAffine _, hV⟩

/-- On a base with affine diagonal it suffices to fit the supported fiber
into an affine open of the source, without reference to a base chart. -/
theorem mem_affineNeighborhoodLocus_iff_exists_isAffineOpen
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S))]
    (hc : IsClosedMap (Z.domRestrict f)) {s : S} :
    s ∈ f.affineNeighborhoodLocus Z ↔
      ∃ W : X.Opens, IsAffineOpen W ∧ f ⁻¹' {s} ∩ Z ⊆ W := by
  rw [mem_affineNeighborhoodLocus_iff_of_isClosedMap f hc]
  refine ⟨fun ⟨_, _, _, W, hw, _, hz⟩ ↦ ⟨W, hw, hz⟩, ?_⟩
  rintro ⟨W, hw, hz⟩
  obtain ⟨B, hb, hs, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  have := hb.isAffineHom_ι
  have : IsAffineHom (f ⁻¹ᵁ B).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f B) inferInstance
  refine ⟨B, hs, hb, W ⊓ f ⁻¹ᵁ B, ?_, inf_le_right, fun x hx ↦
    ⟨hz hx, (show f x ∈ B by rwa [show f x = s from hx.1])⟩⟩
  exact ((f ⁻¹ᵁ B).isAffineOpen_ι_preimage_iff W).mp (hw.preimage _)

/-- A supported fiber with at most one point fits into a single affine
chart, including when the fiber is empty. -/
theorem mem_affineNeighborhoodLocus_of_subsingleton
    (hc : IsClosedMap (Z.domRestrict f)) {s : S}
    (hi : (f ⁻¹' {s} ∩ Z).Subsingleton) : s ∈ f.affineNeighborhoodLocus Z := by
  obtain ⟨B, hb, hs, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top s)
  have he : ∃ W : X.affineOpens, W.val ≤ f ⁻¹ᵁ B ∧ f ⁻¹' {s} ∩ Z ⊆ W.val := by
    by_cases h : (f ⁻¹' {s} ∩ Z).Nonempty
    · obtain ⟨x, hx, hxZ⟩ := h
      change f x = s at hx
      subst s
      obtain ⟨W, hw, hxW, hW⟩ := exists_isAffineOpen_mem_and_subset
        (show x ∈ f ⁻¹ᵁ B from hs)
      exact ⟨⟨W, hw⟩, hW, fun y hy ↦ (hi hy ⟨rfl, hxZ⟩).symm ▸ hxW⟩
    · exact ⟨⟨⊥, isAffineOpen_bot _⟩, bot_le, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  obtain ⟨W, hw, hz⟩ := he
  exact (f.mem_affineNeighborhoodLocus_iff_of_isClosedMap hc).mpr
    ⟨B, hs, hb, W, W.property, hw, hz⟩

/-- Around a fiber with at most one point of `Z`, there are arbitrarily
small affine base charts over which `Z` lies in an affine open. Only
closedness of the map restricted to `Z` is needed. -/
theorem exists_affineOpen_of_isClosedMap_of_subsingleton
    (hc : IsClosedMap (Z.domRestrict f)) {s : S}
    (hi : (f ⁻¹' {s} ∩ Z).Subsingleton) {D : S.Opens} (hsD : s ∈ D) :
    ∃ A : S.Opens, s ∈ A ∧ A ≤ D ∧ IsAffineOpen A ∧
      ∃ V : (f ⁻¹ᵁ A).toScheme.Opens, IsAffineOpen V ∧ (f ⁻¹ᵁ A).ι ⁻¹' Z ⊆ V := by
  obtain ⟨A, ha, hD, hA, W, hw, hle, hz⟩ := f.exists_affineOpen_of_mem_affineNeighborhoodLocus
    (f.mem_affineNeighborhoodLocus_of_subsingleton hc hi) hsD
  exact ⟨A, ha, hD, hA, (f ⁻¹ᵁ A).ι ⁻¹ᵁ W,
    hw.preimage_of_isOpenImmersion _ (by rw [Scheme.Opens.opensRange_ι]; exact hle),
    fun x hx ↦ hz ⟨x.property, hx⟩⟩

/-- A closed injective map on the supported set gives an affine
neighbourhood of the set locally on the base. -/
theorem hasLocallyAffineNeighborhood_of_isClosedMap_of_injOn
    (hc : IsClosedMap (Z.domRestrict f)) (hi : Set.InjOn f Z) :
    f.HasLocallyAffineNeighborhood Z := by
  rw [hasLocallyAffineNeighborhood_iff]
  intro s
  have hs : (f ⁻¹' {s} ∩ Z).Subsingleton :=
    fun _ hx _ hy ↦ hi hx.2 hy.2 ((show _ = s from hx.1).trans (Eq.symm hy.1))
  exact (f.mem_affineNeighborhoodLocus_iff Z).mp
    (f.mem_affineNeighborhoodLocus_of_subsingleton hc hs)

end AlgebraicGeometry.Scheme.Hom
