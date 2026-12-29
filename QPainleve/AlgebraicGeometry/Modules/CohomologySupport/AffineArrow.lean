/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.IsoLocus

/-! # Isomorphism loci in affine models of perfect arrows -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open TauCeti TauCeti.DerivedDeRham

variable {K L : DerivedCategory X.Modules} {φ : K ⟶ L}

/-- Isomorphic arrows have the same relative isomorphism locus. -/
theorem derivedIsoLocus_eq_of_arrow_iso {K' L' : DerivedCategory X.Modules} {ψ : K' ⟶ L'}
    {S : Scheme.{u}} (p : X ⟶ S) (e : Arrow.mk φ ≅ Arrow.mk ψ) :
    derivedIsoLocus p φ = derivedIsoLocus p ψ := by
  ext s
  rw [mem_derivedIsoLocus, mem_derivedIsoLocus]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  exact Arrow.isIso_hom_iff_isIso_hom_of_isIso
    ((linearStalkFunctor x).mapDerivedCategory.mapArrow.map e.hom)

variable {R : CommRingCat.{u}} [HasDerivedCategory.{w'} (Spec R).Modules]
    [HasDerivedCategory.{w''} (ModuleCat.{u} R)] {j : Spec R ⟶ X} [IsOpenImmersion j]
    {M N : DerivedCategory (ModuleCat.{u} R)} {a : M ⟶ N}
    (hM : IsPerfect R M) (hN : IsPerfect R N)
    (e : Arrow.mk ((tilde.functor R).mapDerivedCategory.map a) ≅
      Arrow.mk (j.derivedRestrict.map φ))

include hM hN e

/-- On an affine chart the comparison locus is computed by any perfect model
of the arrow on that chart. -/
theorem preimage_derivedIsoLocus_eq_isoLocus :
    j ⁻¹' derivedIsoLocus (𝟙 X) φ = DerivedCategory.isoLocus a := by
  rw [← derivedIsoLocus_derivedRestrict _ (IsPullback.id_vert j),
    ← derivedIsoLocus_eq_of_arrow_iso _ e, derivedIsoLocus_mapDerivedCategory_tilde_map a hM hN]

/-- Testing on the entire image of an affine scheme is equivalent to derived
base change of the local model, also for non-flat and non-reduced test schemes. -/
theorem image_range_subset_derivedIsoLocus_iff {A : Type u} [CommRing A]
    [HasDerivedCategory (ModuleCat.{u} A)] (f : R →+* A) :
    j '' Set.range (PrimeSpectrum.comap f) ⊆ derivedIsoLocus (𝟙 X) φ ↔
      IsIso ((derivedExtendScalars f).map a) := by
  rw [Set.image_subset_iff, preimage_derivedIsoLocus_eq_isoLocus hM hN e]
  exact DerivedCategory.range_subset_isoLocus_iff a hM hN f

/-- A field-valued point may have any residue extension. -/
theorem mem_derivedIsoLocus_iff_isIso_derivedExtendScalars {F : Type u} [Field F]
    [HasDerivedCategory (ModuleCat.{u} F)] (f : R →+* F)
    {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) :
    j p ∈ derivedIsoLocus (𝟙 X) φ ↔ IsIso ((derivedExtendScalars f).map a) := by
  change p ∈ j ⁻¹' derivedIsoLocus (𝟙 X) φ ↔ _
  rw [preimage_derivedIsoLocus_eq_isoLocus hM hN e]
  exact DerivedCategory.mem_isoLocus_iff a f hp

end AlgebraicGeometry.Scheme.Modules
