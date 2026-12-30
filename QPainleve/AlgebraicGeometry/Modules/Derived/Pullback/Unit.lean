/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.VectorBundle
public import TauCeti.CategoryTheory.Triangulated.IsoLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import QPainleve.Algebra.Homology.Single.Adjunction

/-! # The derived pullback unit on flat sheaves and vector bundles -/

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
theorem derivedPullbackAdj_unit_app_single_comp (n : ℤ) (M : Y.Modules) :
    f.derivedPullbackAdj.unit.app ((singleFunctor _ n).obj M) ≫
      f.totalDirectImage.map ((f.derivedPullbackSingleHom n).app M) =
    (singleFunctor _ n).map ((a).unit.app M) ≫
      ((G).rightDerivedFunctorSingleUnit n).app ((P).obj M) := by
  rw [derivedPullbackSingleHom_app, Functor.rightDerivedFunctorSingleUnit_app_eq]
  simp only [Functor.map_comp]
  have h := f.derivedPullbackAdj.unit.naturality ((singleFunctorIsoCompQ _ n).hom.app M)
  simp only [Functor.id_map, Functor.comp_map] at h
  rw [← reassoc_of% h, derivedPullbackAdj_unit_app_comp_assoc]
  have h' := (G).rightDerivedFunctorUnit.naturality
    (((P).mapCochainComplexSingleFunctor n).hom.app M)
  simp only [Functor.comp_map] at h'
  erw [← reassoc_of% h']
  rw [← Q.map_comp_assoc, (a).mapHomologicalComplex_unit_app_single, Q.map_comp_assoc]
  exact (singleFunctorIsoCompQ _ n).hom.naturality_assoc ((a).unit.app M) _ |>.symm

open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty
open TauCeti.AlgebraicGeometry

/-- For a flat sheaf the two ordinary comparisons together detect invertibility of
the derived adjunction unit. -/
theorem isIso_derivedPullbackAdj_unit_app_single_iff_of_flat (M : Y.Modules) (n : ℤ)
    [PreservesFiniteLimits (tensorLeft M)] :
    IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor _ n).obj M)) ↔
      IsIso ((singleFunctor _ n).map ((a).unit.app M) ≫
        ((G).rightDerivedFunctorSingleUnit n).app ((P).obj M)) := by
  have := f.isIso_derivedPullbackSingleHom_app_of_flat M n
  rw [← f.derivedPullbackAdj_unit_app_single_comp n M, isIso_comp_right_iff]

/-- If the structure sheaf is recovered by the canonical map and higher direct images
vanish, the derived unit is invertible on the thick envelope of vector bundles. -/
theorem triangEnvelope_vectorBundle_le_isoLocus_derivedPullbackAdj_unit
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules))) :
    (ofObj fun V : FiniteLocallyFreeSheaf Y ↦
      (singleFunctor Y.Modules 0).obj V.obj).triangEnvelope ≤
        NatTrans.isoLocus f.derivedPullbackAdj.unit := by
  rw [NatTrans.triangEnvelope_le_isoLocus_iff, ofObj_le_iff]
  intro V
  have : PreservesLimits (tensorLeft V.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree V.obj V.property
  rw [NatTrans.isoLocus_iff]
  rw [f.isIso_derivedPullbackAdj_unit_app_single_iff_of_flat]
  rw [← f.totalDirectImagePullbackIsoOfIsIsoApp_hom hf h V]
  infer_instance

/-- Derived pullback of a line bundle placed in any degree agrees with ordinary pullback. -/
theorem nonempty_iso_derivedPullback_singleFunctor_invertibleSheaf
    (L : InvertibleSheaf Y) (n : ℤ) :
    Nonempty (f.derivedPullback.obj ((singleFunctor _ n).obj L.obj) ≅
      (singleFunctor _ n).obj ((InvertibleSheaf.pullback f).obj L).obj) := by
  have : PreservesLimits (tensorLeft L.obj) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree L.obj
      (Y.isInvertible_le_isFiniteLocallyFree _ L.property)
  have := f.isIso_derivedPullbackSingleHom_app_of_flat L.obj n
  exact ⟨asIso ((f.derivedPullbackSingleHom n).app L.obj) ≪≫
    (singleFunctor _ n).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)⟩

end AlgebraicGeometry.Scheme.Hom
