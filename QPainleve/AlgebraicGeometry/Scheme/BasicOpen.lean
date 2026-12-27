/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

import TauCeti.RingTheory.Spectrum.Prime.Topology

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
  rw [Set.range_subset_iff]
  constructor
  · intro h
    apply Y.toRingedSpace.isUnit_of_isUnit_germ ⊤ _
    intro y _
    rw [← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top]
    exact h y
  intro h y
  have he := Y.basicOpen_of_isUnit h
  rw [← Scheme.preimage_basicOpen_top] at he
  exact he.ge (show y ∈ (⊤ : Y.Opens) by trivial)

/-- The affine basic-open test uses only the homomorphism of coordinate rings. -/
theorem range_SpecMap_subset_basicOpen_iff {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (r : R) :
    Set.range (Spec.map (CommRingCat.ofHom f)) ⊆
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ↔ IsUnit (f r) := by
  change Set.range (PrimeSpectrum.comap f) ⊆ PrimeSpectrum.basicOpen r ↔ _
  rw [Set.range_subset_iff, ← PrimeSpectrum.basicOpen_eq_top_iff, eq_top_iff]
  exact ⟨fun h x _ ↦ h x, fun h x ↦ h (show x ∈ ⊤ by trivial)⟩

end AlgebraicGeometry
