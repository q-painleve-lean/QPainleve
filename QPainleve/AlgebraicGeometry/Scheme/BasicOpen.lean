/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import QPainleve.RingTheory.Spectrum.Prime.Topology

import QPainleve.Topology.Sets.Opens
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

/-- A morphism to an affine scheme lands in a finite intersection of basic opens
exactly when each defining function pulls back to a unit. -/
theorem Scheme.Hom.range_subset_iInf_basicOpen_iff {Y : Scheme.{u}} {R : Type u} [CommRing R]
    {I : Type*} [Finite I] (f : Y ⟶ Spec (.of R)) (g : I → R) :
    Set.range f ⊆ ((⨅ i, PrimeSpectrum.basicOpen (g i) :
      TopologicalSpace.Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)) ↔
      ∀ i, IsUnit (f.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv (g i))) := by
  erw [TopologicalSpace.Opens.subset_iInf_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Scheme.Hom.range_subset_basicOpen_iff, basicOpen_eq_of_affine]
  exact Iff.rfl

end AlgebraicGeometry
