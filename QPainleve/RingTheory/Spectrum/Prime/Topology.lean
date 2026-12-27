/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Algebra.Regular.Pow

/-!
# Regular equations for finite intersections of basic opens

The product of a finite family of regular elements is regular and cuts out
the complement of the intersection of their basic opens.
-/

public section

namespace PrimeSpectrum

/-- A finite intersection of basic opens of regular elements has a regular equation. -/
theorem exists_regular_basicOpen_iInf {R ι : Type*} [CommRing R] [Finite ι] (g : ι → R)
    (hg : ∀ i, IsRegular (g i)) :
    ∃ f : R, IsRegular f ∧ (⨅ i, basicOpen (g i)) = basicOpen f := by
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨∏ i, g i, IsRegular.prod fun i _ ↦ hg i, ?_⟩
  ext x
  rw [TopologicalSpace.Opens.coe_iInf]
  let : x.asIdeal.IsPrime := x.isPrime
  simp [Ideal.IsPrime.prod_mem_iff]

end PrimeSpectrum
