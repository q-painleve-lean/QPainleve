/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Basic
import QPainleve.Topology.Maps.KernImage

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
  let U := W ⊓ f ⁻¹ᵁ A
  have hU : U ≤ f ⁻¹ᵁ A := inf_le_right
  have : IsAffine U.toScheme := ha
  have : IsAffine (X.homOfLE hU).opensRange.toScheme := isAffineOpen_opensRange _
  refine ⟨A, hr, S.basicOpen_le r, hb.basicOpen r, (X.homOfLE hU).opensRange, ‹_›, ?_⟩
  intro x hx
  have hxU : (f ⁻¹ᵁ A).ι x ∈ U := hz ⟨x.property, hx⟩
  obtain ⟨y, hy⟩ := (show (f ⁻¹ᵁ A).ι x ∈ Set.range U.ι by rw [U.range_ι]; exact hxU)
  refine ⟨y, (f ⁻¹ᵁ A).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, X.homOfLE_ι]
  exact hy

/-- Around a fiber with at most one point of `Z`, there are arbitrarily
small affine base charts over which `Z` lies in an affine open. Only
closedness of the map restricted to `Z` is needed. -/
theorem exists_affineOpen_of_isClosedMap_of_subsingleton
    (hc : IsClosedMap (Z.domRestrict f)) {s : S}
    (hi : (f ⁻¹' {s} ∩ Z).Subsingleton) {D : S.Opens} (hsD : s ∈ D) :
    ∃ A : S.Opens, s ∈ A ∧ A ≤ D ∧ IsAffineOpen A ∧
      ∃ V : (f ⁻¹ᵁ A).toScheme.Opens, IsAffineOpen V ∧ (f ⁻¹ᵁ A).ι ⁻¹' Z ⊆ V := by
  obtain ⟨B, hb, hs, hB⟩ := exists_isAffineOpen_mem_and_subset hsD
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
  obtain ⟨A, ha, hab, hA⟩ := f.exists_affineOpen_of_eventually_preimage_inter_subset
    hb hs W.property hw (Z := Z) (by
      exact (IsClosedMap.isOpen_setOf_preimage_singleton_inter_subset
        (f := f) (i := Subtype.val) hc (Subtype.range_coe (s := Z))
        (W.val.isOpen.preimage continuous_subtypeVal)).mem_nhds hz)
  exact ⟨A, ha, hab.trans hB, hA⟩

/-- A closed injective map on the supported set gives an affine
neighbourhood of the set locally on the base. -/
theorem hasLocallyAffineNeighborhood_of_isClosedMap_of_injOn
    (hc : IsClosedMap (Z.domRestrict f)) (hi : Set.InjOn f Z) :
    f.HasLocallyAffineNeighborhood Z := by
  rw [hasLocallyAffineNeighborhood_iff]
  intro s
  have hs : (f ⁻¹' {s} ∩ Z).Subsingleton :=
    fun _ hx _ hy ↦ hi hx.2 hy.2 ((show _ = s from hx.1).trans (Eq.symm hy.1))
  obtain ⟨A, ha, -, hA, V, hv, hz⟩ := f.exists_affineOpen_of_isClosedMap_of_subsingleton hc hs
    (show s ∈ (⊤ : S.Opens) from trivial)
  have : IsAffine A.toScheme := hA
  have : IsAffine V.toScheme := hv
  exact ⟨A, ha, V, isAffineHom_of_isAffine _, hz⟩

end AlgebraicGeometry.Scheme.Hom
