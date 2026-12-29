/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # Open immersions and the isomorphism locus -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism is an open immersion exactly when its image lies in its isomorphism locus. -/
theorem isOpenImmersion_iff_range_subset_isoLocus {X S : Scheme.{u}} (f : X ⟶ S) :
    IsOpenImmersion f ↔ Set.range f ⊆ f.isoLocus := by
  constructor
  · intro h
    exact f.le_isoLocus_iff.mpr (f.isIso_morphismRestrict_of_le_opensRange le_rfl)
  · intro h
    rw [← preimage_eq_top_iff_range_subset] at h
    have : IsIso (f ⁻¹ᵁ f.isoLocus).ι :=
      isIso_of_isOpenImmersion_of_opensRange_eq_top _ ((Scheme.Opens.opensRange_ι _).trans h)
    apply (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (f ⁻¹ᵁ f.isoLocus).ι f).mp
    infer_instance

/-- The isomorphism locus of an open immersion is its open image. -/
@[simp] theorem isoLocus_eq_opensRange {X S : Scheme.{u}} (f : X ⟶ S) [IsOpenImmersion f] :
    f.isoLocus = f.opensRange := by
  refine le_antisymm ?_ (f.isOpenImmersion_iff_range_subset_isoLocus.mp inferInstance)
  have h : Set.range f.isoLocus.ι ⊆ f.isoLocus := (Scheme.Opens.range_ι _).le
  change (f.isoLocus : Set S) ⊆ Set.range f
  simpa only [liftOfRangeSubsetIsoLocus_comp, Scheme.Opens.range_ι] using
    (f.liftOfRangeSubsetIsoLocus f.isoLocus.ι h).range_comp_subset_range f

end AlgebraicGeometry.Scheme.Hom

/-- The isomorphism locus of an open immersion commutes with arbitrary base change. -/
theorem CategoryTheory.IsPullback.isoLocus_eq_preimage_of_isOpenImmersion
    {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [IsOpenImmersion f] (H : IsPullback p q f g) : q.isoLocus = g ⁻¹ᵁ f.isoLocus := by
  have : IsOpenImmersion q := MorphismProperty.of_isPullback H inferInstance
  rw [q.isoLocus_eq_opensRange, f.isoLocus_eq_opensRange,
    Scheme.preimage_opensRange_of_isPullback H]
