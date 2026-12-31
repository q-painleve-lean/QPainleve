/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single.Basic
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.VectorBundle
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import QPainleve.Algebra.Homology.Single.Adjunction

/-! # Restriction and invertibility of the derived pullback unit -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v w
namespace AlgebraicGeometry.Scheme.Hom
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
local notation "P" => Scheme.Modules.pullback f
local notation "G" => Scheme.Modules.pushforward f
local notation "a" => Scheme.Modules.pullbackPushforwardAdjunction f

/-- On a single sheaf the derived adjunction unit followed by the pullback comparison
is the ordinary unit followed by the direct image comparison. -/
@[reassoc]
theorem derivedPullbackTotalDirectImageAdjunction_unit_app_single_comp (n : ℤ) (M : Y.Modules) :
    f.derivedPullbackTotalDirectImageAdjunction.unit.app ((singleFunctor _ n).obj M) ≫
      f.totalDirectImage.map ((f.derivedPullbackSingleHom n).app M) =
    (singleFunctor _ n).map ((a).unit.app M) ≫
      ((G).rightDerivedFunctorSingleUnit n).app ((P).obj M) := by
  rw [derivedPullbackSingleHom_app, Functor.rightDerivedFunctorSingleUnit_app_eq]
  simp only [Functor.map_comp]
  have h := f.derivedPullbackTotalDirectImageAdjunction.unit.naturality
      ((singleFunctorIsoCompQ _ n).hom.app M)
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [← reassoc_of% h, derivedPullbackTotalDirectImageAdjunction_unit_app_comp_assoc]
  have h' := (G).rightDerivedFunctorUnit.naturality
    (((P).mapCochainComplexSingleFunctor n).hom.app M)
  simp only [Functor.comp_map] at h'
  erw [← reassoc_of% h']
  erw [← Q.map_comp_assoc, (a).mapHomologicalComplex_unit_app_single (.up ℤ) n M,
    Q.map_comp_assoc]
  exact (singleFunctorIsoCompQ _ n).hom.naturality_assoc ((a).unit.app M) _ |>.symm

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry

/-- For a flat sheaf the two ordinary comparisons together detect invertibility of
the derived adjunction unit. -/
theorem isIso_derivedPullbackTotalDirectImageAdjunction_unit_app_single_iff_of_flat
    (M : Y.Modules) (n : ℤ)
    [PreservesFiniteLimits (tensorLeft M)] :
    IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app ((singleFunctor _ n).obj M)) ↔
      IsIso ((singleFunctor _ n).map ((a).unit.app M) ≫
        ((G).rightDerivedFunctorSingleUnit n).app ((P).obj M)) := by
  have := f.isIso_derivedPullbackSingleHom_app_of_flat M n
  rw [← f.derivedPullbackTotalDirectImageAdjunction_unit_app_single_comp n M, isIso_comp_right_iff]

/-- The structure sheaf comparison and higher direct image vanishing imply
invertibility of the derived adjunction unit at the structure sheaf. -/
theorem isIso_derivedPullbackTotalDirectImageAdjunction_unit_app_unit
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules))) :
    IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
      ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  let V : FiniteLocallyFreeSheaf Y :=
    ⟨_, Y.isInvertible_le_isFiniteLocallyFree _ (SheafOfModules.isInvertible_unit _)⟩
  have : PreservesLimits (tensorLeft (𝟙_ Y.Modules)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree V.obj V.property
  change IsIso (f.derivedPullbackTotalDirectImageAdjunction.unit.app
      ((singleFunctor Y.Modules 0).obj V.obj))
  rw [f.isIso_derivedPullbackTotalDirectImageAdjunction_unit_app_single_iff_of_flat,
    ← f.totalDirectImagePullbackIsoOfIsIsoApp_hom hf h V]
  infer_instance

end AlgebraicGeometry.Scheme.Hom
