/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic

/-! # The Frobenius equation for morphisms of rational difference connections -/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ}

/-- The rational horizontal equation is equivalent to commutation with
the two semilinear Frobenius maps on generic fibers. -/
theorem comm_iff_semiconj_frobenius (A B : RationalDifferenceConnection σ)
    (φ : (genericFiber X).obj A.bundle ⟶ (genericFiber X).obj B.bundle) :
    A.connectionIso.hom.hom ≫ pullbackGenericMap σ.hom φ = φ.hom ≫ B.connectionIso.hom.hom ↔
      Function.Semiconj φ.hom A.toFrobeniusModule.obj.frobenius B.toFrobeniusModule.obj.frobenius :=
  (A.comm_iff_linearization_comm B φ).trans
    (FrobeniusModuleCat.map_comp_linearization_hom_iff
      (M := A.toFrobeniusModule.obj) (N := B.toFrobeniusModule.obj) φ.hom)

variable {E F : RationalDifferenceConnection σ}

/-- A regular horizontal morphism intertwines the semilinear operators
on the two generic fibers. -/
theorem semiconj_frobenius (f : E ⟶ F) :
    Function.Semiconj ((genericFiber X).map f.hom.hom).hom
      E.toFrobeniusModule.obj.frobenius F.toFrobeniusModule.obj.frobenius := by
  rw [← toWithRationalHom_map_fiberMap, WithRationalHom.fiberMap_hom]
  exact FrobeniusModuleCat.map_frobenius ((toWithRationalHom σ).map f).hom.hom

/-- A bundle map lifts uniquely to a regular map of difference connections
exactly when its generic fibre intertwines the semilinear operators. -/
theorem existsUnique_forgetBundle_map_eq_iff_semiconj (f : A.bundle ⟶ B.bundle) :
    (∃! g : A ⟶ B, (forgetBundle σ).map g = f) ↔
      Function.Semiconj ((genericFiber X).map f).hom
        A.toFrobeniusModule.obj.frobenius B.toFrobeniusModule.obj.frobenius := by
  rw [(forgetBundle σ).map_injective.existsUnique_iff_exists]
  constructor
  · rintro ⟨g, rfl⟩
    exact semiconj_frobenius g
  · intro hs
    let ψ := WithRationalHom.homMk (E := (toWithRationalHom σ).obj A)
      (F := (toWithRationalHom σ).obj B) ((genericFiber X).map f)
      ((A.comm_iff_semiconj_frobenius B _).mpr hs)
    have hψ := comm_of_genericFiber_map_eq ψ (ψ := f) (WithRationalHom.fiberMap_homMk _ _).symm
    exact ⟨homMk f hψ, homMk_hom_hom f hψ⟩

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
