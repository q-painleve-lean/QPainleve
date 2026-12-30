/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.VectorBundle
public import TauCeti.CategoryTheory.Triangulated.IsoLocus
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Restriction
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
import QPainleve.CategoryTheory.Adjunction.Restriction
import QPainleve.Algebra.Homology.Single.Adjunction

/-! # Restriction and invertibility of the derived pullback unit -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v w v' w'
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
  erw [← Q.map_comp_assoc, (a).mapHomologicalComplex_unit_app_single (.up ℤ) n M,
    Q.map_comp_assoc]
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

/-- The structure sheaf comparison and higher direct image vanishing imply
invertibility of the derived adjunction unit at the structure sheaf. -/
theorem isIso_derivedPullbackAdj_unit_app_unit
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q : ℕ, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules))) :
    IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  exact (NatTrans.isoLocus_iff _ _).mp
    (f.triangEnvelope_vectorBundle_le_isoLocus_derivedPullbackAdj_unit hf h _
      (le_triangEnvelope _ _ (ofObj_apply _
        (⟨_, Y.isInvertible_le_isFiniteLocallyFree _
          (SheafOfModules.isInvertible_unit _)⟩ : FiniteLocallyFreeSheaf Y))))

variable (U : Y.Opens) [HasDerivedCategory.{v'} (f ⁻¹ᵁ U).toScheme.Modules]
    [HasDerivedCategory.{w'} U.toScheme.Modules]

/-- The restriction of the unit is invertible exactly when the unit of the restricted
map is invertible at the restricted object. -/
theorem isIso_derivedRestrict_map_derivedPullbackAdj_unit_app_iff
    (K : DerivedCategory Y.Modules) :
    IsIso (U.ι.derivedRestrict.map (f.derivedPullbackAdj.unit.app K)) ↔
      IsIso ((f ∣_ U).derivedPullbackAdj.unit.app (U.ι.derivedRestrict.obj K)) :=
  f.derivedPullbackAdj.isIso_map_unit_app_iff_of_comp (f ∣_ U).derivedPullbackAdj
    U.ι.derivedRestrictAdjunction (f ⁻¹ᵁ U).ι.derivedRestrictAdjunction
    (CommSq.derivedPullbackCompDerivedRestrictIso (CommSq.mk (morphismRestrict_ι f U)).flip)
    (f.restrictTotalDirectImageIso U) K

end AlgebraicGeometry.Scheme.Hom
