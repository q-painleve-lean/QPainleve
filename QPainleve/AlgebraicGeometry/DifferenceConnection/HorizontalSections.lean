/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.SectionsMap
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Frobenius
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Sections
import QPainleve.Algebra.Module.LinearMap.Semiconj

/-! # Rational horizontal maps determined by one affine open -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ} {U : X.Opens} [Nonempty U]

/-- Intertwining can be tested on sections spanning the generic
fibre even when the shifted sections have poles. -/
theorem semiconj_frobenius_iff_forall_sections
    (hs : Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U)) = ⊤)
    (φ : (genericFiber X).obj A.bundle ⟶
      (genericFiber X).obj B.bundle) :
    Function.Semiconj φ.hom A.toFrobeniusModule.obj.frobenius B.toFrobeniusModule.obj.frobenius ↔
      ∀ s, φ.hom (A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s)) =
        B.toFrobeniusModule.obj.frobenius (φ.hom (A.bundle.sectionsToGenericFiber U s)) := by
  change Function.Semiconj φ.hom.hom _ _ ↔ _
  rw [LinearMap.semiconj_iff_of_span_range_eq_top φ.hom.hom _ _ hs]

variable
    {a : Γ(A.bundle.obj, U) → Γ(A.bundle.obj, U)}
    {b : Γ(B.bundle.obj, U) → Γ(B.bundle.obj, U)}
    (ha : Function.Semiconj (A.bundle.sectionsToGenericFiber U) a A.toFrobeniusModule.obj.frobenius)
    (hb : Function.Semiconj (B.bundle.sectionsToGenericFiber U) b B.toFrobeniusModule.obj.frobenius)

include ha hb in
/-- A map on sections induced by a rational horizontal map intertwines
the two shifts wherever it is defined. -/
theorem semiconj_of_fiberMap_sectionsToGenericFiber
    (φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B)
    {f : Γ(A.bundle.obj, U) → Γ(B.bundle.obj, U)}
    (hφ : ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
      B.bundle.sectionsToGenericFiber U (f s)) :
    Function.Semiconj f a b := by
  have he := (A.comm_iff_semiconj_frobenius B _).mp (WithRationalHom.comm φ)
  intro x
  apply B.bundle.sectionsToGenericFiber_injective U
  erw [← hφ, ha, he, hφ, hb]

include ha hb in
/-- An intertwiner linear over the coordinate ring of one affine open
extends uniquely to a rational horizontal map. -/
theorem existsUnique_fiberMap_sectionsToGenericFiber (hU : IsAffineOpen U)
    (f : Γ(A.bundle.obj, U) →ₗ[Γ(X, U)] Γ(B.bundle.obj, U))
    (hf : Function.Semiconj f a b) :
    ∃! φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B,
      ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
        B.bundle.sectionsToGenericFiber U (f s) := by
  obtain ⟨ψ, hψ, hu⟩ := existsUnique_genericFiber_map_of_sections hU f
  have hc : Function.Semiconj ψ.hom A.toFrobeniusModule.obj.frobenius
      B.toFrobeniusModule.obj.frobenius := by
    rw [semiconj_frobenius_iff_forall_sections
      (A.bundle.span_range_sectionsToGenericFiber_eq_top U hU)]
    intro x
    rw [← ha x, hψ, hf, hb, hψ]
  have he := (A.comm_iff_semiconj_frobenius B ψ).mpr hc
  let φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B :=
    WithRationalHom.homMk ψ he
  have hm : WithRationalHom.fiberMap φ = ψ := WithRationalHom.fiberMap_homMk _ _
  refine ⟨φ, ?_, fun η hη ↦ WithRationalHom.hom_ext ((hu _ hη).trans hm.symm)⟩
  intro s
  exact (congrArg (fun u ↦ u.hom (A.bundle.sectionsToGenericFiber U s)) hm).trans (hψ s)

variable {V : X.Opens} [Nonempty V]
    (h : V ≤ σ.hom ⁻¹ᵁ U)
    (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))
    (hB : ∀ x ∈ V, Set.MapsTo B.toFrobeniusModule.obj.frobenius
      (B.bundle.localLattice (σ.hom x)) (B.bundle.localLattice x))

/-- The horizontal equation for a regular bundle map can be checked on
a square of section maps. The source open need not be invariant, and the
target can be shrunk to avoid all poles of the two forward shifts. -/
theorem semiconj_iff_app_frobeniusSections
    (hs : Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U)) = ⊤)
    (f : A.bundle ⟶ B.bundle) :
    Function.Semiconj ((genericFiber X).map f).hom
        A.toFrobeniusModule.obj.frobenius B.toFrobeniusModule.obj.frobenius ↔
      ∀ s, f.hom.app V (A.frobeniusSections h hA s) =
        B.frobeniusSections h hB (f.hom.app U s) := by
  have he (s : Γ(A.bundle.obj, U)) :
      f.hom.app V (A.frobeniusSections h hA s) =
        B.frobeniusSections h hB (f.hom.app U s) ↔
      ((genericFiber X).map f).hom
          (A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s)) =
        B.toFrobeniusModule.obj.frobenius
          (((genericFiber X).map f).hom (A.bundle.sectionsToGenericFiber U s)) := by
    rw [← (B.bundle.sectionsToGenericFiber_injective V).eq_iff,
      sectionsToGenericFiber_naturality f V _, sectionsToGenericFiber_frobeniusSections A h hA s,
      sectionsToGenericFiber_frobeniusSections B h hB _, sectionsToGenericFiber_naturality f U s]
  rw [semiconj_frobenius_iff_forall_sections hs]
  exact forall_congr' fun s ↦ (he s).symm

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
