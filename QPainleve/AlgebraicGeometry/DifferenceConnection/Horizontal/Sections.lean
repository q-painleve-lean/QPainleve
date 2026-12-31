/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.SectionsMap
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic

/-! # Rational horizontal maps determined by one affine open -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ} {U : X.Opens} [Nonempty U]

/-- The rational horizontal equation is equivalent to commutation with
the two semilinear Frobenius maps on generic fibers. -/
theorem comm_iff_semiconj_frobenius (A B : RationalDifferenceConnection σ)
    (φ : (genericFiber X).obj A.bundle ⟶ (genericFiber X).obj B.bundle) :
    A.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom φ = φ.hom ≫ B.connectionIso.hom.hom ↔
      Function.Semiconj φ.hom A.toFrobeniusModule.obj.frobenius B.toFrobeniusModule.obj.frobenius :=
  (A.comm_iff_linearization_comm B φ).trans
    (FrobeniusModuleCat.map_comp_linearization_hom_iff
      (M := A.toFrobeniusModule.obj) (N := B.toFrobeniusModule.obj) φ.hom)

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

/-- A linear map on an affine chart extends uniquely to a rational horizontal
map if it respects the generic shift on a spanning family. Only the shifts
of the chosen sections have to be regular on the chart. -/
theorem existsUnique_fiberMap_sectionsToGenericFiber_of_span (hU : IsAffineOpen U)
    (f : Γ(A.bundle.obj, U) →ₗ[Γ(X, U)] Γ(B.bundle.obj, U))
    {T : Type*} (l r : T → Γ(A.bundle.obj, U))
    (hs : Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U ∘ r)) = ⊤)
    (hl : ∀ x, A.bundle.sectionsToGenericFiber U (l x) =
      A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U (r x)))
    (hf : ∀ x, B.bundle.sectionsToGenericFiber U (f (l x)) =
      B.toFrobeniusModule.obj.frobenius (B.bundle.sectionsToGenericFiber U (f (r x)))) :
    ∃! φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B,
      ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
        B.bundle.sectionsToGenericFiber U (f s) := by
  obtain ⟨ψ, hψ, hu⟩ := existsUnique_genericFiber_map_of_sections hU f
  have hc : ψ.hom.hom.comp A.toFrobeniusModule.obj.frobenius =
      B.toFrobeniusModule.obj.frobenius.comp ψ.hom.hom := by
    apply LinearMap.ext_on_range hs
    intro x
    simp only [Function.comp_apply, LinearMap.comp_apply]
    rw [← hl x, hψ, hψ, hf]
  have he := (A.comm_iff_semiconj_frobenius B ψ).mpr (DFunLike.congr_fun hc)
  let φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B :=
    WithRationalHom.homMk ψ he
  have hm : WithRationalHom.fiberMap φ = ψ := WithRationalHom.fiberMap_homMk _ _
  refine ⟨φ, ?_, fun η hη ↦ WithRationalHom.hom_ext ((hu _ hη).trans hm.symm)⟩
  intro s
  exact (congrArg (fun u ↦ u.hom (A.bundle.sectionsToGenericFiber U s)) hm).trans (hψ s)

include ha hb in
/-- An intertwiner linear over the coordinate ring of one affine open
extends uniquely to a rational horizontal map. -/
theorem existsUnique_fiberMap_sectionsToGenericFiber (hU : IsAffineOpen U)
    (f : Γ(A.bundle.obj, U) →ₗ[Γ(X, U)] Γ(B.bundle.obj, U))
    (hf : Function.Semiconj f a b) :
    ∃! φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B,
      ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
        B.bundle.sectionsToGenericFiber U (f s) := by
  refine existsUnique_fiberMap_sectionsToGenericFiber_of_span (A := A) (B := B) hU f a id
    (A.bundle.span_range_sectionsToGenericFiber_eq_top U hU) ha fun x ↦ ?_
  rw [hf, hb]
  rfl

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
