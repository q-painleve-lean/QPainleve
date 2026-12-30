/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Pushout
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
import QPainleve.Algebra.Homology.DerivedCategory.LeftDerivedFunctor.Square
import TauCeti.Algebra.Homology.ModuleCat.KFlat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# Derived scalar extension across a pushout

The derived comparison is invertible when either the coefficient algebra
or the base change is flat. In the first case cellular resolutions remain
K-flat on restriction. In the second case extension of scalars is exact.
-/

public noncomputable section

open CategoryTheory TauCeti ModuleCat
open CochainComplex

universe u w w' w₁ w₂

namespace DerivedCategory

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} S)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "G" => ModuleCat.restrictScalars (algebraMap S B)
local notation "P" => derivedExtendScalars (algebraMap R S)
local notation "P'" => derivedExtendScalars (algebraMap A B)
local notation "L" => kFlatResolutionFunctor
  (forget (ModuleCat A) ⋙ ModuleCat.free A) (Adjunction.counit (ModuleCat.adj A))
local notation "q" => kFlatResolutionNatTrans
  (forget (ModuleCat A) ⋙ ModuleCat.free A) (Adjunction.counit (ModuleCat.adj A))
local notation "X" => Functor.mapDerivedCategory F ⋙ P
local notation "Y" => P' ⋙ Functor.mapDerivedCategory G

local notation "α" => derivedExtendScalarsCounit (algebraMap A B)
local notation "β" => derivedExtendScalarsCounit (algebraMap R S)

private instance : (Y).IsLeftDerivedFunctor
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α (G).mapDerivedCategory)
    (HomologicalComplex.quasiIso (ModuleCat A) (.up ℤ)) :=
  isLeftDerivedFunctor_comp_of_isLeftDerivedFunctor_extendScalars (algebraMap A B)
    Q (Localization.inverts _ _)
    α (G).mapDerivedCategory

/-- Canonical comparison for an arbitrary pushout, before imposing flatness. -/
def derivedRestrictExtendPushoutHom : X ⟶ Y :=
  Functor.leftDerivedSquareComparison _ _ (restrictExtendPushoutIso R A S B) α β

/-- Either map out of the initial ring may be the flat one. -/
theorem isIso_derivedRestrictExtendPushoutHom_of_flat
    (h : Module.Flat R A ∨ Module.Flat R S) : IsIso (derivedRestrictExtendPushoutHom R A S B) := by
  apply Functor.isIso_leftDerivedSquareComparison _ _ (restrictExtendPushoutIso R A S B) α β
  intro K
  let M := Q.objPreimage K
  refine ⟨(L).obj M, ⟨asIso (Q.map ((q).app M)) ≪≫ Q.objObjPreimageIso K⟩, inferInstance, ?_⟩
  rcases h with hf | hg
  · have := isKFlat_restrictScalars_kFlatResolutionFunctor_obj
      (RingHom.flat_algebraMap_iff.mpr hf) M
    infer_instance
  · have := preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr hg)
    have := Functor.isIso_of_isLeftDerivedFunctor_of_inverts (P) β
      (((extendScalars (algebraMap R S)).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
        (.up ℤ)).inverts Q)
    infer_instance

/-- Comparison with the two derived counits and ordinary tensor cancellation. -/
@[reassoc (attr := simp)]
theorem derivedRestrictExtendPushoutHom_app_comp (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (derivedRestrictExtendPushoutHom R A S B).app (Q.obj K) ≫
      (G).mapDerivedCategory.map ((α).app K) =
    (P).map ((F).mapDerivedCategoryFactors.hom.app K) ≫
      (β).app (((F).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (restrictExtendPushoutIso R A S B) (.up ℤ)).hom.app K) ≫
      (G).mapDerivedCategoryFactors.inv.app ((complexBaseChange (algebraMap A B)).obj K) := by
  exact Functor.leftDerivedSquareComparison_app_comp _ _ (restrictExtendPushoutIso R A S B) α β K

/-- Derived base change when either algebra is flat over the base. -/
def derivedRestrictExtendPushoutIso (h : Module.Flat R A ∨ Module.Flat R S) : X ≅ Y :=
  have := isIso_derivedRestrictExtendPushoutHom_of_flat R A S B h
  asIso (derivedRestrictExtendPushoutHom R A S B)

@[simp]
theorem derivedRestrictExtendPushoutIso_hom (h : Module.Flat R A ∨ Module.Flat R S) :
    (derivedRestrictExtendPushoutIso R A S B h).hom = derivedRestrictExtendPushoutHom R A S B := by
  rfl

/-- The comparison on any representative is compatible with both derived
counits and ordinary tensor cancellation. On a K-flat representative whose
restriction is K-flat, both vertical comparisons are invertible. -/
@[reassoc]
theorem derivedRestrictExtendPushoutIso_hom_app_comp
    (h : Module.Flat R A ∨ Module.Flat R S)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (derivedRestrictExtendPushoutIso R A S B h).hom.app (Q.obj K) ≫
      (G).mapDerivedCategory.map ((derivedExtendScalarsCounit (algebraMap A B)).app K) ≫
      (G).mapDerivedCategoryFactors.hom.app ((complexBaseChange (algebraMap A B)).obj K) =
    (P).map ((F).mapDerivedCategoryFactors.hom.app K) ≫
      (derivedExtendScalarsCounit (algebraMap R S)).app
        (((F).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (restrictExtendPushoutIso R A S B)
        (.up ℤ)).hom.app K) := by
  rw [derivedRestrictExtendPushoutIso_hom, derivedRestrictExtendPushoutHom_app_comp_assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id]

end DerivedCategory
