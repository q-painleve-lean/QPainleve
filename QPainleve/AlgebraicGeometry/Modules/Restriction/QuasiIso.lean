/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Iso
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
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
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, Scheme.Modules.Hom.isIso_iff_forall_bijective_stalkₗ]
  intro x
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  let F := Scheme.Modules.restrictFunctor (𝒰.f i)
  let ψ := (F.mapHomologicalComplex c).map φ
  have : QuasiIso ψ := h i
  have : IsIso ((homologyFunctor _ c n).map ψ) :=
    (quasiIsoAt_iff_isIso_homologyMap ψ n).mp inferInstance
  have : IsIso (F.map (homologyMap φ n)) :=
    (NatIso.isIso_map_iff (F.mapHomologicalComplexCompHomologyFunctorIso c n) φ).mp this
  exact Scheme.Modules.Hom.stalkₗ_bijective_of_isIso_restrictFunctor_map (𝒰.f i) _
    (show 𝒰.f i y ∈ (𝒰.f i).opensRange from ⟨y, rfl⟩)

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
