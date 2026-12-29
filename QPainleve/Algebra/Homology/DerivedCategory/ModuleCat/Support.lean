/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Vanishing
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Localization

/-! # The support of a perfect object -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory (ModuleCat.{u} R))

/-- The nonvanishing locus of a perfect complex is the union of its homology supports. -/
theorem compl_vanishingLocus_eq_iUnion_support (hK : IsPerfect R K) :
    K.vanishingLocusᶜ = ⋃ i : ℤ,
      Module.support R ((homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  ext p
  apply not_iff_not.mp
  rw [Set.mem_compl_iff, not_not, Set.mem_iUnion, not_exists]
  let S := Localization.AtPrime p.asIdeal
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  have hp : p ∈ K.vanishingLocus ↔
      Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ K.vanishingLocus := by
    rw [PrimeSpectrum.localization_comap_range S p.asIdeal.primeCompl]
    exact ⟨fun h q hq ↦ ((PrimeSpectrum.le_iff_specializes q p).mp
      (disjoint_compl_left_iff.mp hq)).mem_open (K.isOpen_vanishingLocus hK) h,
      fun h ↦ h (disjoint_compl_left_iff.mpr le_rfl)⟩
  rw [hp, K.range_subset_vanishingLocus_iff hK,
    isZero_iff_forall_isZero_homologyFunctor_obj]
  refine forall_congr' fun i ↦ ?_
  exact (K.homologyLocalizationIso p.asIdeal.primeCompl i).isZero_iff.trans
    (ModuleCat.isZero_iff_subsingleton.trans Module.notMem_support_iff.symm)

end DerivedCategory
