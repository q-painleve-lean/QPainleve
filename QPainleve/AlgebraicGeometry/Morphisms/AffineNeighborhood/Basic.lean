/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion
import QPainleve.Topology.Sets.Opens

/-! # Relatively affine neighbourhoods of a subset, locally on the base -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (Z : Set X)

/-- The largest open over which there are relative affine neighbourhoods
of the given subset locally on the base. -/
def affineNeighborhoodLocus : S.Opens where
  carrier := {s | ∃ B : S.Opens, s ∈ B ∧ ∃ V : (f ⁻¹ᵁ B).toScheme.Opens,
    IsAffineHom (V.ι ≫ f ∣_ B) ∧ (f ⁻¹ᵁ B).ι ⁻¹' Z ⊆ V}
  is_open' := isOpen_iff_forall_mem_open.mpr fun _ ⟨B, hs, hB⟩ ↦
    ⟨B, fun _ ht ↦ ⟨B, ht, hB⟩, B.isOpen, hs⟩

theorem mem_affineNeighborhoodLocus_iff {s : S} :
    s ∈ f.affineNeighborhoodLocus Z ↔
      ∃ B : S.Opens, s ∈ B ∧ ∃ V : (f ⁻¹ᵁ B).toScheme.Opens,
        IsAffineHom (V.ι ≫ f ∣_ B) ∧ (f ⁻¹ᵁ B).ι ⁻¹' Z ⊆ V := Iff.rfl

/-- Over a neighbourhood of each point of the base the set lies in a
relatively affine open. This need not be a single affine open of `X`. -/
def HasLocallyAffineNeighborhood : Prop :=
  ∀ s : S, s ∈ f.affineNeighborhoodLocus Z

theorem hasLocallyAffineNeighborhood_iff :
    f.HasLocallyAffineNeighborhood Z ↔
      ∀ s : S, ∃ B : S.Opens, s ∈ B ∧ ∃ V : (f ⁻¹ᵁ B).toScheme.Opens,
        IsAffineHom (V.ι ≫ f ∣_ B) ∧ (f ⁻¹ᵁ B).ι ⁻¹' Z ⊆ V := Iff.rfl

@[simp] theorem affineNeighborhoodLocus_eq_top_iff :
    f.affineNeighborhoodLocus Z = ⊤ ↔ f.HasLocallyAffineNeighborhood Z :=
  ⟨fun h s ↦ (show s ∈ f.affineNeighborhoodLocus Z by rw [h]; trivial),
    fun h ↦ top_unique fun s _ ↦ h s⟩

/-- Smaller subsets admit at least the same affine charts. -/
theorem affineNeighborhoodLocus_antitone : Antitone f.affineNeighborhoodLocus := by
  rintro W Z hW s ⟨B, hs, V, hV, hz⟩
  exact ⟨B, hs, V, hV, (Set.preimage_mono hW).trans hz⟩

variable {f Z}

/-- Shrinking the supported set preserves the same affine charts. -/
theorem HasLocallyAffineNeighborhood.mono (h : f.HasLocallyAffineNeighborhood Z)
    {W : Set X} (hW : W ⊆ Z) : f.HasLocallyAffineNeighborhood W := by
  rw [← affineNeighborhoodLocus_eq_top_iff] at h ⊢
  exact top_unique (h.ge.trans (f.affineNeighborhoodLocus_antitone hW))

/-- Around a base point, refine a relative chart inside any prescribed
neighbourhood to affine opens of both the base and the source. -/
theorem exists_affineOpen_of_mem_affineNeighborhoodLocus (f : X ⟶ S)
    {s : S} (h : s ∈ f.affineNeighborhoodLocus Z) {B : S.Opens} (hs : s ∈ B) :
    ∃ D : S.Opens, s ∈ D ∧ D ≤ B ∧ IsAffineOpen D ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ D ∧ f ⁻¹' (D : Set S) ∩ Z ⊆ W := by
  obtain ⟨A, ha, V, hv, hz⟩ := h
  obtain ⟨D, hd, hsD, hle⟩ := exists_isAffineOpen_mem_and_subset
    (show s ∈ A ⊓ B from ⟨ha, hs⟩)
  let g := V.ι ≫ (f ⁻¹ᵁ A).ι
  refine ⟨D, hsD, hle.trans inf_le_right, hd, g.opensRange ⊓ f ⁻¹ᵁ D, ?_, inf_le_right, ?_⟩
  · rw [← g.image_preimage_eq_opensRange_inf, g.isAffineOpen_iff_of_isOpenImmersion,
      ← Scheme.Hom.comp_preimage]
    have he : g ≫ f = (V.ι ≫ f ∣_ A) ≫ A.ι := by simp [g]
    rw [he, Scheme.Hom.comp_preimage]
    exact (hd.preimage_of_isOpenImmersion A.ι (by
      rw [A.opensRange_ι]; exact hle.trans inf_le_left)).preimage _
  · intro x hx
    let y : (f ⁻¹ᵁ A).toScheme := ⟨x, (hle hx.1).1⟩
    exact ⟨⟨⟨y, hz (show y ∈ (f ⁻¹ᵁ A).ι ⁻¹' Z from hx.2)⟩, rfl⟩, hx.1⟩

/-- A global system of charts gives arbitrarily small affine refinements. -/
theorem HasLocallyAffineNeighborhood.exists_affineOpen (h : f.HasLocallyAffineNeighborhood Z)
    {s : S} {B : S.Opens} (hs : s ∈ B) :
    ∃ D : S.Opens, s ∈ D ∧ D ≤ B ∧ IsAffineOpen D ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ D ∧ f ⁻¹' (D : Set S) ∩ Z ⊆ W :=
  f.exists_affineOpen_of_mem_affineNeighborhoodLocus (h s) hs

/-- Affine opens in the source and base give a relative chart if they
contain the supported set over the base open. -/
theorem le_affineNeighborhoodLocus_of_isAffineOpen (f : X ⟶ S)
    {D : S.Opens} (hd : IsAffineOpen D) {W : X.Opens} (hw : IsAffineOpen W)
    (hle : W ≤ f ⁻¹ᵁ D) (hz : f ⁻¹' (D : Set S) ∩ Z ⊆ W) :
    D ≤ f.affineNeighborhoodLocus Z := by
  have : IsAffine D.toScheme := hd
  have : IsAffine ((f ⁻¹ᵁ D).ι ⁻¹ᵁ W).toScheme :=
    hw.preimage_of_isOpenImmersion _ (by rw [Scheme.Opens.opensRange_ι]; exact hle)
  exact fun _ hs ↦ ⟨D, hs, (f ⁻¹ᵁ D).ι ⁻¹ᵁ W, isAffineHom_of_isAffine _,
    fun x hx ↦ hz ⟨x.property, hx⟩⟩

/-- Relative affine neighbourhoods pull back along every change of base. -/
theorem _root_.CategoryTheory.IsPullback.preimage_affineNeighborhoodLocus_le
    {Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S}
    (H : IsPullback p q f g) (Z : Set X) :
    g ⁻¹ᵁ f.affineNeighborhoodLocus Z ≤ q.affineNeighborhoodLocus (p ⁻¹' Z) := by
  intro t ht
  obtain ⟨B, hs, -, hb, W, hw, hle, hz⟩ := f.exists_affineOpen_of_mem_affineNeighborhoodLocus
    (Z := Z) (s := g t) ht (TopologicalSpace.Opens.mem_top _)
  obtain ⟨D, hd, htD, hD⟩ := exists_isAffineOpen_mem_and_subset (show t ∈ g ⁻¹ᵁ B from hs)
  refine q.le_affineNeighborhoodLocus_of_isAffineOpen hd
    (H.isAffineOpen_preimage_inf_preimage hb hw hd hle hD) inf_le_right ?_ htD
  intro y hy
  refine ⟨hz ⟨?_, hy.2⟩, hy.1⟩
  change f (p y) ∈ B
  rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
  exact hD hy.1

/-- Relative affine neighbourhoods persist on restriction to any open of the base. -/
theorem HasLocallyAffineNeighborhood.restrict (h : f.HasLocallyAffineNeighborhood Z)
    (B : S.Opens) : (f ∣_ B).HasLocallyAffineNeighborhood ((f ⁻¹ᵁ B).ι ⁻¹' Z) := by
  rw [← affineNeighborhoodLocus_eq_top_iff] at h ⊢
  have e := (isPullback_morphismRestrict f B).flip.preimage_affineNeighborhoodLocus_le Z
  rw [h, preimage_top] at e
  exact top_unique e

/-- On a closed subset the chart can be complemented by an open disjoint
from the subset. This form is adapted to excision. -/
theorem HasLocallyAffineNeighborhood.exists_cover
    (h : f.HasLocallyAffineNeighborhood Z) (hc : IsClosed Z) :
    ∃ B : S → S.Opens, iSup B = ⊤ ∧
      ∃ U V : ∀ s, (f ⁻¹ᵁ B s).toScheme.Opens, ∀ s,
        U s ⊔ V s = ⊤ ∧ IsAffineHom ((V s).ι ≫ f ∣_ B s) ∧
          Disjoint (U s : Set (f ⁻¹ᵁ B s).toScheme) ((f ⁻¹ᵁ B s).ι ⁻¹' Z) := by
  choose B hb V hv hsub using (f.hasLocallyAffineNeighborhood_iff Z).mp h
  choose U hu hd using fun s ↦ (TopologicalSpace.Opens.closure_subset_iff_exists_disjoint
    (V s)).mp (by rw [(hc.preimage (f ⁻¹ᵁ B s).ι.continuous).closure_eq]; exact hsub s)
  exact ⟨B, top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hb s⟩,
    U, V, fun s ↦ ⟨hu s, hv s, hd s⟩⟩

end AlgebraicGeometry.Scheme.Hom
