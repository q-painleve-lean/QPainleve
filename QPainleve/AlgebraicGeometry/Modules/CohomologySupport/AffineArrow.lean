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

variable {R : CommRingCat.{u}} [HasDerivedCategory.{w'} (Spec R).Modules]
    [HasDerivedCategory.{w''} (ModuleCat.{u} R)] {j : Spec R ⟶ X} [IsOpenImmersion j]
    {M N : DerivedCategory (ModuleCat.{u} R)} {a : M ⟶ N}
    {P : DerivedCategory (ModuleCat.{u} R)} {g : N ⟶ P} {δ : P ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a g δ ∈ distTriang _) (hP : IsPerfect R P)
    (hM : IsPerfect R M) (hN : IsPerfect R N)
    (e : Arrow.mk ((tilde.functor R).mapDerivedCategory.map a) ≅
      Arrow.mk (j.derivedRestrict.map φ))

section

include hT hP e

/-- On an affine chart the comparison locus is computed by any model
whose cone is perfect. -/
theorem preimage_derivedIsoLocus_eq_isoLocus_of_isPerfect_cone :
    j ⁻¹' derivedIsoLocus (𝟙 X) φ = DerivedCategory.isoLocus a := by
  rw [← derivedIsoLocus_derivedRestrict _ (IsPullback.id_vert j),
    ← derivedIsoLocus_eq_of_arrow_iso _ e,
    derivedIsoLocus_mapDerivedCategory_tilde_map_of_isPerfect_cone hT hP]

/-- For a perfect cone, invertibility along the image of any affine test scheme
is equivalent to invertibility after derived base change. -/
theorem image_range_subset_derivedIsoLocus_iff_of_isPerfect_cone {A : Type u} [CommRing A]
    [HasDerivedCategory (ModuleCat.{u} A)] (f : R →+* A) :
    j '' Set.range (PrimeSpectrum.comap f) ⊆ derivedIsoLocus (𝟙 X) φ ↔
      IsIso ((derivedExtendScalars f).map a) := by
  rw [Set.image_subset_iff, preimage_derivedIsoLocus_eq_isoLocus_of_isPerfect_cone hT hP e]
  exact DerivedCategory.range_subset_isoLocus_iff_of_isPerfect_cone hT hP f

end

include hM hN e

/-- On an affine chart the comparison locus is computed by any perfect model
of the arrow on that chart. -/
theorem preimage_derivedIsoLocus_eq_isoLocus :
    j ⁻¹' derivedIsoLocus (𝟙 X) φ = DerivedCategory.isoLocus a := by
  obtain ⟨P, hP, g, δ, hT⟩ := ObjectProperty.distinguished_cocone_triangle (IsPerfect R) a hM hN
  exact preimage_derivedIsoLocus_eq_isoLocus_of_isPerfect_cone hT hP e

/-- Testing on the entire image of an affine scheme is equivalent to derived
base change of the local model, also for non-flat and non-reduced test schemes. -/
theorem image_range_subset_derivedIsoLocus_iff {A : Type u} [CommRing A]
    [HasDerivedCategory (ModuleCat.{u} A)] (f : R →+* A) :
    j '' Set.range (PrimeSpectrum.comap f) ⊆ derivedIsoLocus (𝟙 X) φ ↔
      IsIso ((derivedExtendScalars f).map a) := by
  obtain ⟨P, hP, g, δ, hT⟩ := ObjectProperty.distinguished_cocone_triangle (IsPerfect R) a hM hN
  exact image_range_subset_derivedIsoLocus_iff_of_isPerfect_cone hT hP e f

end AlgebraicGeometry.Scheme.Modules
