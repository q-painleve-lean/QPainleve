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

private def restrictExtendIso [Module.Flat R A] : L ⋙ Q ⋙ X ≅ L ⋙ Z := by
  let α := Functor.whiskerLeft (L) (restrictExtendToComplex R A S B)
  haveI : IsIso α := by
    refine (NatTrans.isIso_iff_isIso_app _).mpr (fun K ↦ ?_)
    have := isKFlat_restrictScalars_kFlatResolutionFunctor_obj
      (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat R A)) K
    dsimp only [α, restrictExtendToComplex, Functor.whiskerLeft_app, NatTrans.comp_app,
      Functor.whiskerRight_app]
    infer_instance
  exact asIso α

private def extendRestrictIso : L ⋙ Q ⋙ Y ≅ L ⋙ Z := by
  let β := Functor.whiskerLeft (L) (extendRestrictToComplex A S B)
  haveI : IsIso β := by
    refine (NatTrans.isIso_iff_isIso_app _).mpr (fun K ↦ ?_)
    dsimp only [β, extendRestrictToComplex, Functor.whiskerLeft_app, NatTrans.comp_app,
      Functor.whiskerRight_app]
    infer_instance
  exact asIso β

private def resolvedComparison [Module.Flat R A] : L ⋙ Q ⋙ X ≅ L ⋙ Q ⋙ Y :=
  restrictExtendIso R A S B ≪≫ (extendRestrictIso A S B).symm

private def resolutionQIso : L ⋙ Q ≅ 𝟭 _ ⋙ Q := by
  haveI : IsIso (Functor.whiskerRight (q) Q) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (fun K ↦ by
      change IsIso (Q.map ((q).app K))
      infer_instance)
  exact asIso (Functor.whiskerRight (q) Q)

private def pushoutComparison [Module.Flat R A] : Q ⋙ X ≅ Q ⋙ Y := by
  let e := resolutionQIso A
  exact Functor.isoWhiskerRight e.symm (X) ≪≫ resolvedComparison R A S B ≪≫
    Functor.isoWhiskerRight e (Y)

/-- Derived base change for a flat algebra and an arbitrary base map. -/
def derivedRestrictExtendPushoutIso [Module.Flat R A] : X ≅ Y :=
  (Localization.fullyFaithfulWhiskeringLeft Q (HomologicalComplex.quasiIso _ _) _).preimageIso
    (pushoutComparison R A S B)

private theorem resolvedComparison_comp [Module.Flat R A]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (resolvedComparison R A S B).hom.app K ≫
      (extendRestrictToComplex A S B).app ((L).obj K) =
        (restrictExtendToComplex R A S B).app ((L).obj K) := by
  change ((restrictExtendIso R A S B).hom.app K ≫ (extendRestrictIso A S B).inv.app K) ≫
    (extendRestrictIso A S B).hom.app K = (restrictExtendIso R A S B).hom.app K
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem pushoutComparison_comp [Module.Flat R A]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (pushoutComparison R A S B).hom.app K ≫ (extendRestrictToComplex A S B).app K =
      (restrictExtendToComplex R A S B).app K := by
  let e := resolutionQIso A
  change ((X).map (e.inv.app K) ≫ (resolvedComparison R A S B).hom.app K ≫
    (Y).map (e.hom.app K)) ≫ _ = _
  rw [Category.assoc, Category.assoc]
  change _ ≫ _ ≫ (Q ⋙ Y).map ((q).app K) ≫ _ = _
  erw [(extendRestrictToComplex A S B).naturality ((q).app K), ← Category.assoc
    ((resolvedComparison R A S B).hom.app K), resolvedComparison_comp,
    ← (restrictExtendToComplex R A S B).naturality]
  change (X).map (e.inv.app K) ≫ (X).map (e.hom.app K) ≫ _ = _
  rw [← Category.assoc, ← Functor.map_comp, e.inv_hom_id_app, (X).map_id, Category.id_comp]
  rfl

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
  have he : Functor.whiskerLeft Q (derivedRestrictExtendPushoutIso R A S B).hom =
      (pushoutComparison R A S B).hom :=
    (Localization.fullyFaithfulWhiskeringLeft Q (HomologicalComplex.quasiIso _ _) _).map_preimage _
  have h := NatTrans.congr_app he K
  rw [Functor.whiskerLeft_app] at h
  rw [h]
  exact pushoutComparison_comp R A S B K

end DerivedCategory
