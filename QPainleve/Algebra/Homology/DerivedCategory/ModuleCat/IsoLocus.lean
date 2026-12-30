/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Vanishing

/-! # The isomorphism locus of a morphism between perfect objects -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] {K L : DerivedCategory (ModuleCat.{u} R)}
    (φ : K ⟶ L)

open CategoryTheory.Pretriangulated

/-- The locus where a map is an isomorphism on derived fibres. -/
def isoLocus : Set (PrimeSpectrum R) :=
  {p | let := HasDerivedCategory.standard (ModuleCat.{u} p.asIdeal.ResidueField)
       IsIso ((derivedExtendScalars (algebraMap R p.asIdeal.ResidueField)).map φ)}

variable {φ}

/-- The isomorphism locus is independent of the cone chosen to compute it. -/
theorem isoLocus_eq_vanishingLocus {Z : DerivedCategory (ModuleCat.{u} R)}
    {g : L ⟶ Z} {h : Z ⟶ K⟦(1 : ℤ)⟧} (ht : Triangle.mk φ g h ∈ distTriang _) :
    isoLocus φ = Z.vanishingLocus := by
  ext p
  let := HasDerivedCategory.standard (ModuleCat.{u} p.asIdeal.ResidueField)
  let f := algebraMap R p.asIdeal.ResidueField
  have hp : p.asIdeal = RingHom.ker f := by ext; simp [f]
  rw [Z.mem_vanishingLocus_iff f hp]
  exact (Triangle.isZero₃_iff_isIso₁ _
    ((derivedExtendScalars f).map_distinguished _ ht)).symm

variable (φ)

/-- Being an isomorphism on the derived fibre may be tested after any field extension. -/
theorem mem_isoLocus_iff {F : Type u} [Field F] [HasDerivedCategory.{w'} (ModuleCat.{u} F)]
    (f : R →+* F) {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f) :
    p ∈ isoLocus φ ↔ IsIso ((derivedExtendScalars f).map φ) := by
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle φ
  rw [isoLocus_eq_vanishingLocus ht, Z.mem_vanishingLocus_iff f hp]
  exact Triangle.isZero₃_iff_isIso₁ _ ((derivedExtendScalars f).map_distinguished _ ht)

/-- Isomorphisms between perfect complexes can be detected on an open set. -/
theorem isOpen_isoLocus (hK : IsPerfect R K) (hL : IsPerfect R L) :
    IsOpen (isoLocus φ) := by
  obtain ⟨Z, hZ, g, h, ht⟩ := ObjectProperty.distinguished_cocone_triangle
    (IsPerfect R) φ hK hL
  rw [isoLocus_eq_vanishingLocus ht]
  exact Z.isOpen_vanishingLocus hZ

/-- A map of perfect objects is invertible precisely when its isomorphism locus
is the whole spectrum. -/
theorem isoLocus_eq_univ_iff (hK : IsPerfect R K) (hL : IsPerfect R L) :
    isoLocus φ = Set.univ ↔ IsIso φ := by
  obtain ⟨Z, hZ, g, h, ht⟩ := ObjectProperty.distinguished_cocone_triangle
    (IsPerfect R) φ hK hL
  rw [isoLocus_eq_vanishingLocus ht, Z.vanishingLocus_eq_univ_iff hZ]
  exact Triangle.isZero₃_iff_isIso₁ _ ht

variable [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- The isomorphism locus commutes with arbitrary derived base change. -/
theorem isoLocus_derivedExtendScalars (f : R →+* S) :
    isoLocus ((derivedExtendScalars f).map φ) = PrimeSpectrum.comap f ⁻¹' isoLocus φ := by
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle φ
  rw [isoLocus_eq_vanishingLocus ht, ← Z.vanishingLocus_derivedExtendScalars f]
  exact isoLocus_eq_vanishingLocus ((derivedExtendScalars f).map_distinguished _ ht)

/-- A perfect cone suffices to detect invertibility after arbitrary derived base change. -/
theorem range_subset_isoLocus_iff_of_isPerfect_cone {φ : K ⟶ L}
    {Z : DerivedCategory (ModuleCat.{u} R)} {g : L ⟶ Z} {h : Z ⟶ K⟦(1 : ℤ)⟧}
    (ht : Triangle.mk φ g h ∈ distTriang _) (hZ : IsPerfect R Z) (f : R →+* S) :
    Set.range (PrimeSpectrum.comap f) ⊆ isoLocus φ ↔ IsIso ((derivedExtendScalars f).map φ) := by
  rw [isoLocus_eq_vanishingLocus ht, Z.range_subset_vanishingLocus_iff hZ]
  exact Triangle.isZero₃_iff_isIso₁ _ ((derivedExtendScalars f).map_distinguished _ ht)

/-- Universal property of the isomorphism open. -/
theorem range_subset_isoLocus_iff (hK : IsPerfect R K) (hL : IsPerfect R L) (f : R →+* S) :
    Set.range (PrimeSpectrum.comap f) ⊆ isoLocus φ ↔ IsIso ((derivedExtendScalars f).map φ) := by
  obtain ⟨Z, hZ, g, h, ht⟩ := ObjectProperty.distinguished_cocone_triangle
    (IsPerfect R) φ hK hL
  exact range_subset_isoLocus_iff_of_isPerfect_cone ht hZ f

end DerivedCategory
