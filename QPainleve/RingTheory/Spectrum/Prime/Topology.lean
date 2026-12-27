/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
import QPainleve.Topology.Sets.Opens

import Mathlib.Algebra.Regular.Pow
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Regular equations for finite intersections of basic opens

The product of a finite family of regular elements is regular and cuts out
the complement of the intersection of their basic opens.
-/

public section

namespace PrimeSpectrum

/-- A finite intersection of basic opens of regular elements has a regular equation. -/
theorem exists_regular_basicOpen_iInf {R ι : Type*} [CommSemiring R] [Finite ι] (g : ι → R)
    (hg : ∀ i, IsRegular (g i)) :
    ∃ f : R, IsRegular f ∧ (⨅ i, basicOpen (g i)) = basicOpen f := by
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨∏ i, g i, IsRegular.prod fun i _ ↦ hg i, ?_⟩
  ext x
  rw [TopologicalSpace.Opens.coe_iInf]
  let : x.asIdeal.IsPrime := x.isPrime
  simp [Ideal.IsPrime.prod_mem_iff]

/-- The comap of a semiring homomorphism lands in a basic open precisely when
the defining element maps to a unit. -/
theorem range_comap_subset_basicOpen_iff {R B : Type*} [CommSemiring R] [CommSemiring B]
    (f : R →+* B) (r : R) :
    Set.range (comap f) ⊆ basicOpen r ↔ IsUnit (f r) := by
  rw [← Set.preimage_eq_univ_iff, ← basicOpen_eq_top_iff, ← comap_basicOpen]
  rw [← TopologicalSpace.Opens.coe_eq_univ]
  rfl

/-- A semiring homomorphism sends a finite family to units precisely when
its map on spectra lands in the intersection of their basic opens. -/
theorem range_comap_subset_iInf_basicOpen_iff {R B I : Type*} [CommSemiring R] [CommSemiring B]
    [Finite I] (f : R →+* B) (g : I → R) :
    Set.range (comap f) ⊆ (⨅ i, basicOpen (g i) : TopologicalSpace.Opens (PrimeSpectrum R)) ↔
      ∀ i, IsUnit (f (g i)) := by
  rw [TopologicalSpace.Opens.subset_iInf_iff]
  exact forall_congr' fun i ↦ range_comap_subset_basicOpen_iff f (g i)

end PrimeSpectrum
