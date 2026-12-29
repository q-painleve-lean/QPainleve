/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Pushout
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
import TauCeti.Algebra.Homology.ModuleCat.KFlat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# Derived scalar extension across a pushout

When the coefficient algebra is flat over the base, its cellular
resolutions remain K-flat on restriction. Thus extension to a new base
commutes with restriction without requiring the base change to be flat.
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

local notation "Z" => complexBaseChange (algebraMap A B) ⋙
  Functor.mapHomologicalComplex G (ComplexShape.up ℤ) ⋙ Q

private def restrictExtendToComplex : Q ⋙ X ⟶ Z :=
  Functor.whiskerRight (F).mapDerivedCategoryFactors.hom (P) ≫
    Functor.whiskerLeft ((F).mapHomologicalComplex (.up ℤ))
      (derivedExtendScalarsCounit (algebraMap R S)) ≫
    Functor.whiskerRight
      (NatIso.mapHomologicalComplex (restrictExtendPushoutIso R A S B) (.up ℤ)).hom Q

private def extendRestrictToComplex : Q ⋙ Y ⟶ Z :=
  Functor.whiskerRight (derivedExtendScalarsCounit (algebraMap A B)) (G).mapDerivedCategory ≫
    Functor.whiskerLeft (complexBaseChange (algebraMap A B)) (G).mapDerivedCategoryFactors.hom

local notation "W" => HomologicalComplex.quasiIso (ModuleCat A) (ComplexShape.up ℤ)

private theorem isIso_extendRestrictToComplex_app
    (K : CochainComplex (ModuleCat.{u} A) ℤ) [K.IsKFlat] :
    IsIso ((extendRestrictToComplex A S B).app K) := by
  dsimp only [extendRestrictToComplex, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

private instance : (Y).IsLeftDerivedFunctor (extendRestrictToComplex A S B) W := by
  apply (isLeftDerivedFunctor_extendScalars_iff_isIso (algebraMap A B) _
    ((G).mapHomologicalComplex_upToQuasiIso_Q_inverts_quasiIso (.up ℤ)) _).mpr
  intro K hK
  exact isIso_extendRestrictToComplex_app A S B K

private def pushoutComparison : X ⟶ Y :=
  (Y).leftDerivedLift (extendRestrictToComplex A S B) W (X) (restrictExtendToComplex R A S B)

private instance [Module.Flat R A] : IsIso (pushoutComparison R A S B) := by
  rw [(CochainComplex.KFlat.localizerMorphism (ModuleCat A)).isIso_iff_of_hasLeftResolutions Q]
  intro K
  rw [CochainComplex.KFlat.localizerMorphism_functor, ObjectProperty.ι_obj]
  refine (NatTrans.isIso_app_iff_of_iso (pushoutComparison R A S B)
    (asIso (Q.map ((q).app K.obj)))).mp ?_
  have := isKFlat_restrictScalars_kFlatResolutionFunctor_obj
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R A)) K.obj
  have := isIso_extendRestrictToComplex_app A S B ((L).obj K.obj)
  refine IsIso.of_isIso_fac_right ((Y).leftDerived_fac_app (extendRestrictToComplex A S B)
    W (X) (restrictExtendToComplex R A S B) ((L).obj K.obj)) (hh := ?_)
  dsimp only [restrictExtendToComplex, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

/-- Derived base change for a flat algebra and an arbitrary base map. -/
def derivedRestrictExtendPushoutIso [Module.Flat R A] : X ≅ Y :=
  asIso (pushoutComparison R A S B)

/-- The comparison on any representative is compatible with both derived
counits and ordinary tensor cancellation. On a K-flat representative whose
restriction is K-flat, both vertical comparisons are invertible. -/
@[reassoc]
theorem derivedRestrictExtendPushoutIso_hom_app_comp [Module.Flat R A]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (derivedRestrictExtendPushoutIso R A S B).hom.app (Q.obj K) ≫
      (G).mapDerivedCategory.map ((derivedExtendScalarsCounit (algebraMap A B)).app K) ≫
      (G).mapDerivedCategoryFactors.hom.app ((complexBaseChange (algebraMap A B)).obj K) =
    (P).map ((F).mapDerivedCategoryFactors.hom.app K) ≫
      (derivedExtendScalarsCounit (algebraMap R S)).app
        (((F).mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex (restrictExtendPushoutIso R A S B)
        (.up ℤ)).hom.app K) := by
  exact (Y).leftDerived_fac_app (extendRestrictToComplex A S B) W (X)
    (restrictExtendToComplex R A S B) K

end DerivedCategory
