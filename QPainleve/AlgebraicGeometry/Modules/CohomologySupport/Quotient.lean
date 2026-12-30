/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.AffineArrow
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Arrow
public import TauCeti.RingTheory.Spectrum.Prime.Topology

/-! # Testing a perfect arrow on a closed subscheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open TauCeti TauCeti.DerivedDeRham

variable {K L : DerivedCategory X.Modules} {φ : K ⟶ L}
    (I : X.IdealSheafData)

omit [HasDerivedCategory X.Modules] in
private theorem image_range_comap_quotientMk {W : X.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec '' Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))) =
      (I.support : Set X) ∩ W := by
  have hr : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))) =
      hW.fromSpec ⁻¹' (I.support : Set X) := by
    rw [I.fromSpec_preimage_support hW]
    exact PrimeSpectrum.range_comap_quotientMk_eq_zeroLocus _
  erw [hr, Set.image_preimage_eq_inter_range, hW.range_fromSpec]

/-- For an affine arrow with perfect cone, test the isomorphism locus along the closed
subscheme by derived extension to its full quotient ring. -/
theorem inter_subset_derivedIsoLocus_iff_isIso_quotient_of_isPerfect_cone
    {W : X.Opens} (hW : IsAffineOpen W)
    [HasDerivedCategory.{w'} (Spec Γ(X, W)).Modules]
    [HasDerivedCategory.{w''} (ModuleCat.{u} Γ(X, W))]
    [HasDerivedCategory (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))]
    {M N : DerivedCategory (ModuleCat.{u} Γ(X, W))} {a : M ⟶ N}
    {P : DerivedCategory (ModuleCat.{u} Γ(X, W))} {g : N ⟶ P} {δ : P ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a g δ ∈ distTriang _) (hP : IsPerfect Γ(X, W) P)
    (e : Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
      Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) :
    (I.support : Set X) ∩ W ⊆ derivedIsoLocus (𝟙 X) φ ↔
      IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a) := by
  rw [← image_range_subset_derivedIsoLocus_iff_of_isPerfect_cone hT hP e,
    image_range_comap_quotientMk]


/-- On one affine chart test the isomorphism locus along the closed
subscheme by derived extension to its full quotient ring. -/
theorem inter_subset_derivedIsoLocus_iff_isIso_quotient {W : X.Opens} (hW : IsAffineOpen W)
    [HasDerivedCategory.{w'} (Spec Γ(X, W)).Modules]
    [HasDerivedCategory.{w''} (ModuleCat.{u} Γ(X, W))]
    [HasDerivedCategory (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))]
    {M N : DerivedCategory (ModuleCat.{u} Γ(X, W))} {a : M ⟶ N}
    (hM : IsPerfect Γ(X, W) M) (hN : IsPerfect Γ(X, W) N)
    (e : Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
      Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) :
    (I.support : Set X) ∩ W ⊆ derivedIsoLocus (𝟙 X) φ ↔
      IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a) := by
  rw [← image_range_subset_derivedIsoLocus_iff hM hN e, image_range_comap_quotientMk]

variable (φ : K ⟶ L)

private abbrev allModels : Prop :=
  ∀ (W : X.Opens) (hW : IsAffineOpen W),
    letI := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
    letI := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
    ∀ {M N : DerivedCategory (ModuleCat.{u} Γ(X, W))} {a : M ⟶ N},
      IsPerfect Γ(X, W) M → IsPerfect Γ(X, W) N →
      (Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
        Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) →
      IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a)

private abbrev someModels : Prop :=
  ∀ x ∈ I.support, ∃ (W : X.Opens) (hW : IsAffineOpen W), x ∈ W ∧
    letI := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
    letI := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
    ∃ (M N : DerivedCategory (ModuleCat.{u} Γ(X, W))) (a : M ⟶ N),
      IsPerfect Γ(X, W) M ∧ IsPerfect Γ(X, W) N ∧
      Nonempty (Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
        Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) ∧
      IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a)

private theorem forall_isIso_quotient_of_support_subset
    (h : (I.support : Set X) ⊆ derivedIsoLocus (𝟙 X) φ) : allModels I φ := by
  intro W hW
  let := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
  let := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
  intro M N a hM hN e
  exact (inter_subset_derivedIsoLocus_iff_isIso_quotient I hW hM hN e).mp
    (Set.inter_subset_left.trans h)

private theorem support_subset_of_exists_isIso_quotient
    (h : someModels I φ) : (I.support : Set X) ⊆ derivedIsoLocus (𝟙 X) φ := by
  intro x hx
  obtain ⟨W, hW, hxW, M, N, a, hM, hN, ⟨e⟩, ha⟩ := h x hx
  let := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
  let := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
  exact (inter_subset_derivedIsoLocus_iff_isIso_quotient I hW hM hN e).mpr ha ⟨hx, hxW⟩

variable (hK : isPerfect X K) (hL : isPerfect X L)

include hK hL

private theorem exists_isIso_quotient_of_forall (h : allModels I φ) : someModels I φ := by
  intro x _
  obtain ⟨W, hW, hx, _, M, N, a, hM, hN, ⟨e⟩⟩ :=
    exists_isAffineOpen_isPerfect_arrow_iso φ hK hL (show x ∈ (⊤ : X.Opens) from trivial)
  let := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
  let := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
  exact ⟨W, hW, hx, M, N, a, hM, hN, ⟨e⟩,
    h W hW hM hN e⟩

/-- A perfect arrow is invertible along the boundary exactly when every
affine perfect model becomes invertible on the quotient. -/
theorem support_subset_derivedIsoLocus_iff_forall_isIso_quotient :
    (I.support : Set X) ⊆ derivedIsoLocus (𝟙 X) φ ↔
      ∀ (W : X.Opens) (hW : IsAffineOpen W),
        letI := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
        letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
        letI := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
        ∀ {M N : DerivedCategory (ModuleCat.{u} Γ(X, W))} {a : M ⟶ N},
          IsPerfect Γ(X, W) M → IsPerfect Γ(X, W) N →
          (Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
            Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) →
          IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a) :=
  ⟨forall_isIso_quotient_of_support_subset I φ, fun h ↦
    support_subset_of_exists_isIso_quotient I φ (exists_isIso_quotient_of_forall I φ hK hL h)⟩

/-- A perfect arrow is invertible on stalks along the closed subscheme
if and only if a cover of the boundary admits perfect models which become
invertible after derived extension to the quotient. -/
theorem support_subset_derivedIsoLocus_iff_exists_isIso_quotient :
    (I.support : Set X) ⊆ derivedIsoLocus (𝟙 X) φ ↔
      ∀ x ∈ I.support, ∃ (W : X.Opens) (hW : IsAffineOpen W), x ∈ W ∧
        letI := HasDerivedCategory.standard (Spec Γ(X, W)).Modules
        letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
        letI := HasDerivedCategory.standard (ModuleCat.{u} (Γ(X, W) ⧸ I.ideal ⟨W, hW⟩))
        ∃ (M N : DerivedCategory (ModuleCat.{u} Γ(X, W))) (a : M ⟶ N),
          IsPerfect Γ(X, W) M ∧ IsPerfect Γ(X, W) N ∧
          Nonempty (Arrow.mk ((tilde.functor Γ(X, W)).mapDerivedCategory.map a) ≅
            Arrow.mk (hW.fromSpec.derivedRestrict.map φ)) ∧
          IsIso ((derivedExtendScalars (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))).map a) :=
  ⟨fun h ↦ exists_isIso_quotient_of_forall I φ hK hL
    (forall_isIso_quotient_of_support_subset I φ h), support_subset_of_exists_isIso_quotient I φ⟩

end AlgebraicGeometry.Scheme.Modules
