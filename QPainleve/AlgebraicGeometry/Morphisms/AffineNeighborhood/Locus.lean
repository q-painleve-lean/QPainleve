/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Restriction and the universal property of the affine neighbourhood locus -/

public section

open CategoryTheory AlgebraicGeometry

universe u

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

namespace CategoryTheory.IsPullback

/-- An open change of base preserves and reflects the locus where the
supported set admits affine neighbourhoods locally on the base. -/
theorem affineNeighborhoodLocus_eq_preimage (H : IsPullback p q f g)
    [IsOpenImmersion g] (Z : Set X) :
    q.affineNeighborhoodLocus (p ⁻¹' Z) = g ⁻¹ᵁ f.affineNeighborhoodLocus Z := by
  refine le_antisymm ?_ (H.preimage_affineNeighborhoodLocus_le Z)
  have : IsOpenImmersion p := MorphismProperty.of_isPullback H.flip inferInstance
  intro t ht
  obtain ⟨B, hs, -, hb, W, hw, hle, hz⟩ :=
    q.exists_affineOpen_of_mem_affineNeighborhoodLocus ht (TopologicalSpace.Opens.mem_top _)
  have e : f ⁻¹' (g ''ᵁ B : S.Opens) = p '' (q ⁻¹' (B : Set T)) :=
    (Scheme.image_preimage_eq_of_isPullback H.flip B).symm
  refine f.le_affineNeighborhoodLocus_of_isAffineOpen (hb.image_of_isOpenImmersion g)
    (hw.image_of_isOpenImmersion p) ?_ ?_ (show g t ∈ g ''ᵁ B from ⟨t, hs, rfl⟩)
  · change p '' (W : Set Y) ⊆ f ⁻¹' (g ''ᵁ B : S.Opens)
    rw [e]
    exact Set.image_mono hle
  · rw [e, ← Set.image_inter_preimage]
    exact Set.image_mono hz

/-- A chart maps into the locus precisely when the restricted supported
set admits local affine neighbourhoods everywhere on that chart. -/
theorem opensRange_le_affineNeighborhoodLocus_iff (H : IsPullback p q f g)
    [IsOpenImmersion g] (Z : Set X) :
    g.opensRange ≤ f.affineNeighborhoodLocus Z ↔
      q.HasLocallyAffineNeighborhood (p ⁻¹' Z) := by
  rw [← Scheme.Hom.affineNeighborhoodLocus_eq_top_iff,
    H.affineNeighborhoodLocus_eq_preimage, Scheme.Hom.preimage_eq_top_iff_range_subset]
  rfl

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Hom

/-- This is the largest open on which relative affine neighbourhoods exist locally. -/
theorem le_affineNeighborhoodLocus_iff (f : X ⟶ S) (Z : Set X) (U : S.Opens) :
    U ≤ f.affineNeighborhoodLocus Z ↔
      (f ∣_ U).HasLocallyAffineNeighborhood ((f ⁻¹ᵁ U).ι ⁻¹' Z) := by
  simpa only [Scheme.Opens.opensRange_ι] using
    (isPullback_morphismRestrict f U).flip.opensRange_le_affineNeighborhoodLocus_iff Z

end AlgebraicGeometry.Scheme.Hom
