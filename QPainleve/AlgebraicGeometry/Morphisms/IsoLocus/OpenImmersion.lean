/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Open immersions and the isomorphism locus -/

public section

open CategoryTheory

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

end AlgebraicGeometry.Scheme.Hom
