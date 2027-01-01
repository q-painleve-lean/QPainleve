/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Spectrum.Prime.AcyclicLocus
public import QPainleve.RingTheory.Spectrum.Prime.Geometric.Basic

/-! # Geometric tests for bijectivity of a linear map -/

public section

open Function Module

universe u

namespace LinearMap

variable {R : Type u} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N)

/-- Bijectivity between finite modules with projective target is detected on
geometric fibres, including over a nonreduced base. -/
theorem bijective_iff_forall_geometric
    [Module.Finite R M] [Module.Finite R N] [Projective R N] :
    Bijective f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Bijective (f.baseChange K) := by
  rw [← acyclicLocus_eq_univ_iff, ← Set.univ_subset_iff]
  have h := PrimeSpectrum.range_comap_subset_iff_forall_geometric (RingHom.id R)
    f.acyclicLocus (fun K _ _ g ↦ let := g.toAlgebra; Bijective (f.baseChange K))
    (fun K _ _ g p hp ↦ by
      let := g.toAlgebra
      exact f.mem_acyclicLocus_iff_of_field p K hp.symm)
  rw [PrimeSpectrum.comap_id, Set.range_id'] at h
  rw [h]
  constructor
  · intro hb K _ _ _
    specialize hb K (algebraMap R K)
    rw [RingHom.comp_id, toAlgebra_algebraMap] at hb
    exact hb
  · intro hb K _ _ g
    let := g.toAlgebra
    exact hb K

end LinearMap
