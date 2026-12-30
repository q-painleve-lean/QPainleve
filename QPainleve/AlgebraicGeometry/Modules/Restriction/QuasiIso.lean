/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Local tests for quasi-isomorphisms of complexes of module sheaves -/

public section

open CategoryTheory CategoryTheory.Functor HomologicalComplex AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v

variable {X Y U V : Scheme.{u}} {ι : Type*} {c : ComplexShape ι}

/-- Detect quasi-isomorphisms on the members of an arbitrary scheme open cover.
The members need not be presented as open subsets. -/
theorem AlgebraicGeometry.Scheme.OpenCover.quasiIso_of_restrictFunctor_map
    (𝒰 : X.OpenCover.{v}) {K L : HomologicalComplex X.Modules c} (φ : K ⟶ L)
    (h : ∀ i, QuasiIso (((Scheme.Modules.restrictFunctor (𝒰.f i)).mapHomologicalComplex c).map φ)) :
    QuasiIso φ := by
  have hF : JointlyReflectIsomorphisms (fun i ↦ Scheme.Modules.restrictFunctor (𝒰.f i)) := by
    constructor
    intro A B ψ hψ
    exact (isIso_iff_of_isOpenCover_opensRange 𝒰.f 𝒰.isOpenCover_opensRange ψ).mpr fun i ↦
      (NatIso.isIso_map_iff (restrictFunctorIsoPullback (𝒰.f i)) ψ).mp (hψ i)
  exact (hF.quasiIso_iff φ).mpr h

/-- In a commutative square of schemes with open horizontal maps, the
quasi-isomorphism test for pullback commutes with restriction. -/
theorem CategoryTheory.CommSq.quasiIso_map_restrictFunctor_map_pullback_iff
    {p : Y ⟶ X} {r : V ⟶ U} {i : U ⟶ X} {j : V ⟶ Y} (sq : CommSq j r p i)
    [IsOpenImmersion i] [IsOpenImmersion j]
    {K L : HomologicalComplex X.Modules c} (φ : K ⟶ L) :
    QuasiIso (((restrictFunctor j).mapHomologicalComplex c).map
      (((pullback p).mapHomologicalComplex c).map φ)) ↔
    QuasiIso (((pullback r).mapHomologicalComplex c).map
      (((restrictFunctor i).mapHomologicalComplex c).map φ)) := by
  let e := isoWhiskerLeft (pullback p) (restrictFunctorIsoPullback j) ≪≫
    pullbackCompIsoOfCommSq sq ≪≫ isoWhiskerRight (restrictFunctorIsoPullback i).symm (pullback r)
  exact NatIso.quasiIso_map_iff (mapHomologicalComplexCompIso e c) φ
