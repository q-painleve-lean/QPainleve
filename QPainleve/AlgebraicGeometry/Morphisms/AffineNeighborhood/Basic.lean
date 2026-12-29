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
