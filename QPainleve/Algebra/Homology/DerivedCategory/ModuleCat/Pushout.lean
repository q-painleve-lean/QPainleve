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

private def resolvedComparison [Module.Flat R A] :
    L ⋙ Q ⋙ X ≅ L ⋙ Q ⋙ Y := by
  let α := Functor.whiskerLeft ((L) ⋙ (F).mapHomologicalComplex (.up ℤ))
    (derivedExtendScalarsCounit (algebraMap R S))
  let β := Functor.whiskerLeft (L) (derivedExtendScalarsCounit (algebraMap A B))
  haveI : IsIso α := by
    refine (NatTrans.isIso_iff_isIso_app _).mpr (fun K ↦ ?_)
    have := isKFlat_restrictScalars_kFlatResolutionFunctor_obj
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R A)) K
    change IsIso ((derivedExtendScalarsCounit (algebraMap R S)).app
      (((F).mapHomologicalComplex (.up ℤ)).obj ((L).obj K)))
    infer_instance
  haveI : IsIso β := by
    refine (NatTrans.isIso_iff_isIso_app _).mpr (fun K ↦ ?_)
    change IsIso ((derivedExtendScalarsCounit (algebraMap A B)).app ((L).obj K))
    infer_instance
  exact Functor.isoWhiskerLeft (L) (Functor.isoWhiskerRight (F).mapDerivedCategoryFactors P) ≪≫
    asIso α ≪≫
    Functor.isoWhiskerLeft (L) (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (restrictExtendPushoutIso R A S B) (.up ℤ)) Q) ≪≫
    Functor.isoWhiskerLeft ((L) ⋙ complexBaseChange (algebraMap A B))
      (G).mapDerivedCategoryFactors.symm ≪≫
    Functor.isoWhiskerRight (asIso β).symm (G).mapDerivedCategory

private def pushoutComparison [Module.Flat R A] : Q ⋙ X ≅ Q ⋙ Y := by
  haveI : IsIso (Functor.whiskerRight (q) Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun K ↦ by
      change IsIso (Q.map ((q).app K))
      infer_instance)
  let e := asIso (Functor.whiskerRight (q) Q)
  exact Functor.isoWhiskerRight e.symm (X) ≪≫ resolvedComparison R A S B ≪≫
    Functor.isoWhiskerRight e (Y)

/-- Derived base change for a flat algebra and an arbitrary base map. -/
def derivedRestrictExtendPushoutIso [Module.Flat R A] : X ≅ Y :=
  (Localization.fullyFaithfulWhiskeringLeft Q (HomologicalComplex.quasiIso _ _) _).preimageIso
    (pushoutComparison R A S B)

end DerivedCategory
