/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.FpqcCover.Open
public import QPainleve.AlgebraicGeometry.Morphisms.Pullback.Restrict
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-! # Descent of the isomorphism locus along flat open maps -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- Isomorphisms on the restricted square descend as soon as the
chosen chart covers its target in the fpqc topology. -/
theorem le_isoLocus_iff_of_isFpqcCover_resLE (H : IsPullback p q f g)
    {U : S.Opens} {V : T.Opens} (e : V ≤ g ⁻¹ᵁ U) (hc : IsFpqcCover (g.resLE U V e)) :
    U ≤ f.isoLocus ↔ V ≤ q.isoLocus := by
  refine ⟨fun h ↦ e.trans ((g.preimage_mono h).trans
    (f.preimage_isoLocus_le_of_isPullback H.flip)), ?_⟩
  rw [Scheme.Hom.le_isoLocus_iff, Scheme.Hom.le_isoLocus_iff]
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _)
    (Q := @IsFpqcCover) (H.morphismRestrict_resLE e).flip hc

/-- The isomorphism locus commutes with flat open base change. -/
theorem isoLocus_eq_preimage (H : IsPullback p q f g) [Flat g] (hg : IsOpenMap g) :
    q.isoLocus = g ⁻¹ᵁ f.isoLocus := by
  exact g.eq_preimage_of_isFpqcCover_resLE hg fun _ _ e ↦
    H.le_isoLocus_iff_of_isFpqcCover_resLE e

end CategoryTheory.IsPullback
