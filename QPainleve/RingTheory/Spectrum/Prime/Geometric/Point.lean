/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-! # Lifting geometric points through finite type morphisms -/

public section

namespace PrimeSpectrum

variable {R S K : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Field K] [Algebra R K]

/-- For a finite type algebra and an algebraically closed field, lifting a geometric
point is equivalent to lifting the underlying prime. -/
theorem nonempty_algHom_iff_mem_range_comap [Algebra.FiniteType R S] [IsAlgClosed K] :
    Nonempty (S →ₐ[R] K) ↔ comap (algebraMap R K) ⊥ ∈ Set.range (comap (algebraMap R S)) := by
  refine ⟨fun ⟨f⟩ ↦ f.comap_mem_range_comap_algebraMap ⊥, fun h ↦ ?_⟩
  obtain ⟨P, hP⟩ := h
  have hft : (Algebra.ofId R S).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨f, _⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker (Algebra.ofId R S)
    hft (Algebra.ofId R K) P hP
  exact ⟨f⟩

end PrimeSpectrum
