/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.IsoLocus
public import QPainleve.RingTheory.Spectrum.Prime.Geometric.Basic

/-! # Perfect objects on geometric fibres -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

local notation "basePoint" X:arg =>
  LocallyDiscrete.mk (Opposite.op (Opposite.op (CommAlgCat.of X X)))

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (K : DerivedCategory (ModuleCat.{u} R))

open CategoryTheory.Limits

variable [HasDerivedCategory.{w'} (ModuleCat.{u} S)] (f : R →+* S)

/-- Arbitrary change of base gives a single projective of rank `r` if and
only if the geometric fibres over the new base have the prescribed ranks. -/
theorem exists_single_projective_iff_geometric (hK : IsPerfect R K) (j : ℤ) (r : ℕ) :
    (∃ M : ModuleCat.{u} S,
      (CommAlgCat.finiteProjectiveOfRank S r).prop (basePoint S) M ∧
      Nonempty ((derivedExtendScalars f).obj K ≅ (singleFunctor _ j).obj M)) ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : S →+* F) (i : ℤ),
        K.fieldHomologyRank (g.comp f) i = if i = j then (r : Cardinal) else 0 := by
  rw [← K.range_subset_singleDegreeHomologyRankLocus_iff hK f j r]
  exact PrimeSpectrum.range_comap_subset_iff_forall_geometric f _
    (fun _ _ _ a ↦ ∀ i, K.fieldHomologyRank a i = if i = j then (r : Cardinal) else 0)
    (fun _ _ _ g _ hp ↦ K.mem_singleDegreeHomologyRankLocus_iff g hp j r)

/-- An invertible module in degree zero is detected on geometric fibres
even over nonreduced base rings. -/
theorem exists_single_invertible_iff_geometric (hK : IsPerfect R K) :
    (∃ M : ModuleCat.{u} S, Module.Invertible S M ∧
      Nonempty ((derivedExtendScalars f).obj K ≅ (singleFunctor _ 0).obj M)) ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : S →+* F) (i : ℤ),
        K.fieldHomologyRank (g.comp f) i = if i = 0 then 1 else 0 := by
  simpa only [CommAlgCat.finiteProjectiveOfRank_one_iff, Nat.cast_one] using
    K.exists_single_projective_iff_geometric f hK 0 1

/-- Derived geometric fibres detect vanishing after any affine base change. -/
theorem isZero_derivedExtendScalars_iff_geometric (hK : IsPerfect R K) :
    IsZero ((derivedExtendScalars f).obj K) ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : S →+* F),
        let := HasDerivedCategory.standard (ModuleCat.{u} F)
        IsZero ((derivedExtendScalars (g.comp f)).obj K) := by
  rw [← K.range_subset_vanishingLocus_iff hK f]
  exact PrimeSpectrum.range_comap_subset_iff_forall_geometric f _
    (fun F _ _ a ↦
      let := HasDerivedCategory.standard (ModuleCat.{u} F)
      IsZero ((derivedExtendScalars a).obj K))
    (fun F _ _ g _ hp ↦ by
      let := HasDerivedCategory.standard (ModuleCat.{u} F)
      exact K.mem_vanishingLocus_iff g hp)

variable {K} {L : DerivedCategory (ModuleCat.{u} R)}

/-- Geometric fibres detect isomorphisms between perfect objects. -/
theorem isIso_derivedExtendScalars_iff_geometric (φ : K ⟶ L)
    (hK : IsPerfect R K) (hL : IsPerfect R L) :
    IsIso ((derivedExtendScalars f).map φ) ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : S →+* F),
        let := HasDerivedCategory.standard (ModuleCat.{u} F)
        IsIso ((derivedExtendScalars (g.comp f)).map φ) := by
  rw [← range_subset_isoLocus_iff φ hK hL f]
  exact PrimeSpectrum.range_comap_subset_iff_forall_geometric f _
    (fun F _ _ a ↦
      let := HasDerivedCategory.standard (ModuleCat.{u} F)
      IsIso ((derivedExtendScalars a).map φ))
    (fun F _ _ g _ hp ↦ by
      let := HasDerivedCategory.standard (ModuleCat.{u} F)
      exact mem_isoLocus_iff φ g hp)

end DerivedCategory
