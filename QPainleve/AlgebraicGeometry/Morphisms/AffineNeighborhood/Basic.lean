/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import QPainleve.Topology.Sets.Opens

/-! # Relatively affine neighbourhoods of a subset, locally on the base -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (Z : Set X)

/-- Over a neighbourhood of each point of the base the set lies in a
relatively affine open. This need not be a single affine open of `X`. -/
def HasLocallyAffineNeighborhood : Prop :=
  ∀ s : S, ∃ B : S.Opens, s ∈ B ∧ ∃ V : (f ⁻¹ᵁ B).toScheme.Opens,
    IsAffineHom (V.ι ≫ f ∣_ B) ∧ (f ⁻¹ᵁ B).ι ⁻¹' Z ⊆ V

theorem hasLocallyAffineNeighborhood_iff :
    f.HasLocallyAffineNeighborhood Z ↔
      ∀ s : S, ∃ B : S.Opens, s ∈ B ∧ ∃ V : (f ⁻¹ᵁ B).toScheme.Opens,
        IsAffineHom (V.ι ≫ f ∣_ B) ∧ (f ⁻¹ᵁ B).ι ⁻¹' Z ⊆ V := Iff.rfl

variable {f Z}

/-- Shrinking the supported set preserves the same affine charts. -/
theorem HasLocallyAffineNeighborhood.mono (h : f.HasLocallyAffineNeighborhood Z)
    {W : Set X} (hW : W ⊆ Z) : f.HasLocallyAffineNeighborhood W := by
  intro s
  obtain ⟨B, hs, V, hV, hz⟩ := h s
  exact ⟨B, hs, V, hV, (Set.preimage_mono hW).trans hz⟩

/-- Around a base point, refine a relative chart inside any prescribed
neighbourhood to affine opens of both the base and the source. -/
theorem HasLocallyAffineNeighborhood.exists_affineOpen (h : f.HasLocallyAffineNeighborhood Z)
    {s : S} {B : S.Opens} (hs : s ∈ B) :
    ∃ D : S.Opens, s ∈ D ∧ D ≤ B ∧ IsAffineOpen D ∧
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ D ∧ f ⁻¹' (D : Set S) ∩ Z ⊆ W := by
  obtain ⟨A, ha, V, hv, hz⟩ := h s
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

/-- Relative affine neighbourhoods persist on restriction to any open of the base. -/
theorem HasLocallyAffineNeighborhood.restrict (h : f.HasLocallyAffineNeighborhood Z)
    (B : S.Opens) : (f ∣_ B).HasLocallyAffineNeighborhood ((f ⁻¹ᵁ B).ι ⁻¹' Z) := by
  intro s
  obtain ⟨D, hs, hDB, hd, W, hw, hW, hz⟩ := h.exists_affineOpen s.property
  let A := B.ι ⁻¹ᵁ D
  let U := (f ∣_ B) ⁻¹ᵁ A
  let g := U.ι ≫ (f ⁻¹ᵁ B).ι
  have he : g.opensRange = f ⁻¹ᵁ D := by
    unfold g U A
    rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
    rw [image_morphismRestrict_preimage, B.ι.image_preimage_eq_opensRange_inf,
      B.opensRange_ι, inf_eq_right.mpr hDB]
  have : IsAffine A.toScheme := hd.preimage_of_isOpenImmersion B.ι (by
    rw [B.opensRange_ι]; exact hDB)
  have : IsAffine (g ⁻¹ᵁ W).toScheme := hw.preimage_of_isOpenImmersion g (he ▸ hW)
  refine ⟨A, hs, g ⁻¹ᵁ W, isAffineHom_of_isAffine _, fun x hx ↦ hz ⟨?_, hx⟩⟩
  change f x.val.val ∈ D
  rw [← morphismRestrict_base_coe f B x.val]
  exact x.property

/-- On a closed subset the chart can be complemented by an open disjoint
from the subset. This form is adapted to excision. -/
theorem HasLocallyAffineNeighborhood.exists_cover
    (h : f.HasLocallyAffineNeighborhood Z) (hc : IsClosed Z) :
    ∃ B : S → S.Opens, iSup B = ⊤ ∧
      ∃ U V : ∀ s, (f ⁻¹ᵁ B s).toScheme.Opens, ∀ s,
        U s ⊔ V s = ⊤ ∧ IsAffineHom ((V s).ι ≫ f ∣_ B s) ∧
          Disjoint (U s : Set (f ⁻¹ᵁ B s).toScheme) ((f ⁻¹ᵁ B s).ι ⁻¹' Z) := by
  choose B hb V hv hsub using h
  choose U hu hd using fun s ↦ (TopologicalSpace.Opens.closure_subset_iff_exists_disjoint
    (V s)).mp (by rw [(hc.preimage (f ⁻¹ᵁ B s).ι.continuous).closure_eq]; exact hsub s)
  exact ⟨B, top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hb s⟩,
    U, V, fun s ↦ ⟨hu s, hv s, hd s⟩⟩

end AlgebraicGeometry.Scheme.Hom
