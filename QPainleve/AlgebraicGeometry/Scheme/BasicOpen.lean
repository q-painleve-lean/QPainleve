/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import QPainleve.RingTheory.Spectrum.Prime.Topology

import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Morphisms with image in a basic open

A scheme morphism lands in a basic open precisely when the defining global section
pulls back to a unit. For a morphism between affine schemes the test takes place
in the source coordinate ring.
-/

public section

namespace AlgebraicGeometry

universe u

/-- A morphism lands in a basic open exactly when the defining section pulls back to a unit. -/
theorem Scheme.Hom.range_subset_basicOpen_iff {Y Z : Scheme.{u}} (f : Y ⟶ Z) (g : Γ(Z, ⊤)) :
    Set.range f ⊆ Z.basicOpen g ↔ IsUnit (f.appTop.hom g) := by
  rw [← f.preimage_eq_top_iff_range_subset]
  constructor
  · intro h
    have hu := f.isUnit_appLE_of_le_preimage_basicOpen g le_rfl (le_top.trans h.ge)
    rw [Scheme.Hom.appLE_eq_app] at hu
    exact hu
  · intro h
    rw [Scheme.preimage_basicOpen_top, Y.basicOpen_of_isUnit h]

/-- The affine basic-open test uses only the homomorphism of coordinate rings. -/
theorem range_SpecMap_subset_basicOpen_iff {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (r : R) :
    Set.range (Spec.map (CommRingCat.ofHom f)) ⊆
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ↔ IsUnit (f r) :=
  PrimeSpectrum.range_comap_subset_basicOpen_iff f r

end AlgebraicGeometry
