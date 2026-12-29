/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Basic

/-! # The vanishing open of a perfect object -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (K : DerivedCategory (ModuleCat.{u} R))

open CategoryTheory.Limits

/-- The open where a perfect complex vanishes after derived pullback. -/
def vanishingLocus : Set (PrimeSpectrum R) := K.singleDegreeHomologyRankLocus 0 0

/-- The derived fibre at a field-valued point vanishes exactly when all its ranks vanish. -/
theorem isZero_derivedExtendScalars_iff_forall_fieldHomologyRank_eq_zero
    {F : Type u} [Field F] [HasDerivedCategory.{w'} (ModuleCat.{u} F)] (f : R →+* F) :
    IsZero ((derivedExtendScalars f).obj K) ↔ ∀ i, K.fieldHomologyRank f i = 0 := by
  rw [isZero_iff_forall_isZero_homologyFunctor_obj]
  exact forall_congr' fun i ↦ by
    rw [fieldHomologyRank_eq, rank_zero_iff, ModuleCat.isZero_iff_subsingleton]

/-- Test the vanishing locus using any field over the point. -/
theorem mem_vanishingLocus_iff {F : Type u} [Field F]
    [HasDerivedCategory.{w'} (ModuleCat.{u} F)] (f : R →+* F)
    {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) :
    p ∈ K.vanishingLocus ↔ IsZero ((derivedExtendScalars f).obj K) := by
  rw [vanishingLocus, K.mem_singleDegreeHomologyRankLocus_iff f hp,
    K.isZero_derivedExtendScalars_iff_forall_fieldHomologyRank_eq_zero]
  simp only [Nat.cast_zero, ite_self]

theorem isOpen_vanishingLocus (hK : IsPerfect R K) : IsOpen K.vanishingLocus :=
  K.isOpen_singleDegreeHomologyRankLocus hK _ _

/-- A perfect object is zero exactly when every derived fibre is zero. -/
theorem vanishingLocus_eq_univ_iff (hK : IsPerfect R K) :
    K.vanishingLocus = Set.univ ↔ IsZero K := by
  erw [vanishingLocus, K.singleDegreeHomologyRankLocus_eq_univ_iff hK,
    exists_iso_singleFunctor_iff, CommAlgCat.finiteProjectiveOfRank_zero_iff,
    isZero_iff_forall_isZero_homologyFunctor_obj]
  rw [and_comm]
  exact and_forall_ne (p := fun i ↦ IsZero ((homologyFunctor (ModuleCat R) i).obj K)) 0

variable [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

theorem vanishingLocus_derivedExtendScalars (f : R →+* S) :
    ((derivedExtendScalars f).obj K).vanishingLocus =
      PrimeSpectrum.comap f ⁻¹' K.vanishingLocus :=
  K.singleDegreeHomologyRankLocus_derivedExtendScalars f 0 0

/-- An arbitrary affine base change kills a perfect complex precisely if
its image lies in the vanishing open. -/
theorem range_subset_vanishingLocus_iff (hK : IsPerfect R K) (f : R →+* S) :
    Set.range (PrimeSpectrum.comap f) ⊆ K.vanishingLocus ↔
      IsZero ((derivedExtendScalars f).obj K) := by
  rw [← vanishingLocus_eq_univ_iff _
    (hK.baseChange f (derivedExtendScalars f) (derivedExtendScalarsCounit f)),
    vanishingLocus_derivedExtendScalars, Set.preimage_eq_univ_iff]

end DerivedCategory
