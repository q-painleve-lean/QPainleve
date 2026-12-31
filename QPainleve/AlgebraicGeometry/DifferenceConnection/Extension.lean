/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.LocalLattice.Sections
public import TauCeti.AlgebraicGeometry.DifferenceConnection.LocalLattice

/-! # Extending a rational horizontal morphism across the complement of an affine open -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ} {U : X.Opens} [Nonempty U]

/-- If a rational horizontal map is already defined on sections of an
affine open, the remaining tests for a regular horizontal lift are exactly
preservation of the local lattices outside that open. -/
theorem existsUnique_toWithRationalHom_map_eq_iff_forall_notMem
    (φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B)
    (hU : IsAffineOpen U)
    (hφ : Set.MapsTo (WithRationalHom.fiberMap φ).hom
      (Set.range (A.bundle.sectionsToGenericFiber U))
      (Set.range (B.bundle.sectionsToGenericFiber U))) :
    (∃! f : A ⟶ B, (toWithRationalHom σ).map f = φ) ↔
      ∀ x ∉ U, ∀ v ∈ A.bundle.localLattice x,
        (WithRationalHom.fiberMap φ).hom v ∈ B.bundle.localLattice x := by
  rw [existsUnique_toWithRationalHom_map_eq_iff_forall_point]
  refine ⟨fun h x _ _ hv ↦ h x _ hv, fun h x ↦ ?_⟩
  by_cases hx : x ∈ U
  · rw [A.bundle.localLattice_eq_span_range hU hx, B.bundle.localLattice_eq_span_range hU hx]
    exact Submodule.mapsTo_span
      (f := (WithRationalHom.fiberMap φ).hom.hom.restrictScalars (X.stalkSubring x)) hφ
  · exact h x hx

variable (φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B)
    (hU : IsAffineOpen U) {T : Γ(A.bundle.obj, U) → Γ(B.bundle.obj, U)}
    (hφ : ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
      B.bundle.sectionsToGenericFiber U (T s))

include hU hφ

/-- Agreement on the affine sections determines the rational map. -/
theorem toWithRationalHom_map_eq_iff_app_eq (f : A ⟶ B) :
    (toWithRationalHom σ).map f = φ ↔ ∀ s, f.hom.hom.hom.app U s = T s := by
  rw [toWithRationalHom_map_eq_iff]
  constructor
  · intro h s
    apply B.bundle.sectionsToGenericFiber_injective U
    erw [sectionsToGenericFiber_naturality, h, hφ]
  · intro h
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_on_range (A.bundle.span_range_sectionsToGenericFiber_eq_top U hU)
    intro s
    exact (sectionsToGenericFiber_naturality f.hom.hom U s).symm.trans
      ((congrArg (B.bundle.sectionsToGenericFiber U) (h s)).trans (hφ s).symm)

/-- A map of affine sections with a given rational horizontal extension
comes from a unique regular horizontal morphism if and only if that
extension preserves the lattices at the missing points. -/
theorem existsUnique_app_eq_iff_forall_notMem :
    (∃! f : A ⟶ B, ∀ s, f.hom.hom.hom.app U s = T s) ↔
      ∀ x ∉ U, ∀ v ∈ A.bundle.localLattice x,
        (WithRationalHom.fiberMap φ).hom v ∈ B.bundle.localLattice x := by
  simpa only [toWithRationalHom_map_eq_iff_app_eq φ hU hφ] using
    existsUnique_toWithRationalHom_map_eq_iff_forall_notMem φ hU
      (Set.mapsTo_range_iff.mpr fun s ↦ ⟨T s, (hφ s).symm⟩)

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
