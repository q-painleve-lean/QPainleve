/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import all TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-! # The right derived functor as an absolute derived functor on complexes

The K-injective construction gives a comparison on the homotopy category.
Transport it to complexes so that it can be paired with a left derived functor
constructed using a derivability structure on complexes.
-/

public noncomputable section

open CategoryTheory DerivedCategory

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

section

variable [Preadditive C] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive]

local notation "π" C:arg => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Fh" => F.mapHomotopyCategory (ComplexShape.up ℤ)

/-- Apply the functor termwise and localize, or first pass to the homotopy category. -/
def mapHomologicalComplexCompQIso :
    (Fc) ⋙ Q ≅ (π C) ⋙ (Fh) ⋙ Qh :=
  isoWhiskerLeft _ (quotientCompQhIso D).symm ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight (F.mapHomotopyCategoryFactors _).symm _ ≪≫ associator _ _ _

@[simp] theorem mapHomologicalComplexCompQIso_hom_app (K : CochainComplex C ℤ) :
    F.mapHomologicalComplexCompQIso.hom.app K =
      (quotientCompQhIso D).inv.app ((Fc).obj K) ≫
        Qh.map ((F.mapHomotopyCategoryFactors _).inv.app K) := by
  simp [mapHomologicalComplexCompQIso]

@[simp] theorem mapHomologicalComplexCompQIso_inv_app (K : CochainComplex C ℤ) :
    F.mapHomologicalComplexCompQIso.inv.app K =
      Qh.map ((F.mapHomotopyCategoryFactors _).hom.app K) ≫
        (quotientCompQhIso D).hom.app ((Fc).obj K) := by
  simp [mapHomologicalComplexCompQIso]

end

variable [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    [TauCeti.HasKInjectiveResolutions C] (F : C ⥤ D) [F.Additive]

local notation "π" C:arg => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The comparison from termwise application to the right derived functor. -/
def rightDerivedFunctorUnit :
    (Fc) ⋙ Q ⟶ Q ⋙ F.rightDerivedFunctor :=
  F.mapHomologicalComplexCompQIso.hom ≫ whiskerLeft (π C) F.rightDerivedFunctorUnith ≫
    (associator _ _ _).inv ≫ whiskerRight (quotientCompQhIso C).hom _

@[reassoc] theorem rightDerivedFunctorUnit_app (K : CochainComplex C ℤ) :
    F.rightDerivedFunctorUnit.app K =
      F.mapHomologicalComplexCompQIso.hom.app K ≫
        F.rightDerivedFunctorUnith.app ((π C).obj K) ≫
        F.rightDerivedFunctor.map ((quotientCompQhIso C).hom.app K) := by
  simp [rightDerivedFunctorUnit]

/-- The comparison for a single object is the comparison on its single complex,
transported along the canonical identifications with single functors. -/
@[reassoc]
theorem rightDerivedFunctorSingleUnit_app_eq (n : ℤ) (M : C) :
    (F.rightDerivedFunctorSingleUnit n).app M =
      (singleFunctorIsoCompQ D n).hom.app (F.obj M) ≫
        Q.map ((F.mapCochainComplexSingleFunctor n).inv.app M) ≫
        F.rightDerivedFunctorUnit.app ((CochainComplex.singleFunctor C n).obj M) ≫
        F.rightDerivedFunctor.map ((singleFunctorIsoCompQ C n).inv.app M) := by
  rw [rightDerivedFunctorUnit_app, rightDerivedFunctorSingleUnit_app,
    mapHomologicalComplexCompQIso_hom_app]
  simp only [map_comp, Category.assoc]
  have h := (quotientCompQhIso D).inv.naturality ((F.mapCochainComplexSingleFunctor n).inv.app M)
  simp only [comp_map] at h
  rw [reassoc_of% h]
  have hi (K : CochainComplex C ℤ) :
      Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) = 𝟙 _ := Qh.map_id _
  rw [hi]
  exact (congrArg (fun z ↦ _ ≫ _ ≫ _ ≫ z) (Category.id_comp _)).symm

instance isIso_rightDerivedFunctorUnit_app (K : CochainComplex C ℤ)
    [IsIso (F.rightDerivedFunctorUnith.app ((π C).obj K))] :
    IsIso (F.rightDerivedFunctorUnit.app K) := by
  rw [rightDerivedFunctorUnit_app]
  infer_instance

instance : F.rightDerivedFunctor.IsRightDerivedFunctor F.rightDerivedFunctorUnit
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  have : IsLeftKanExtension _ F.mapHomologicalComplexCompQIso.hom :=
    (isPointwiseLeftKanExtensionOfIsoOfIsLocalization
      (HomologicalComplex.homotopyEquivalences C (.up ℤ))
      F.mapHomologicalComplexCompQIso).isLeftKanExtension
  rw [isRightDerivedFunctor_iff_isLeftKanExtension,
    ← isLeftKanExtension_iff_postcompose F.mapHomologicalComplexCompQIso.hom Q
      (quotientCompQhIso C) F.rightDerivedFunctorUnith F.rightDerivedFunctorUnit rfl]
  rw [← isRightDerivedFunctor_iff_isLeftKanExtension _ _ (HomotopyCategory.quasiIso C (.up ℤ))]
  infer_instance

instance isRightDerivedFunctor_comp_of_rightDerivedFunctorUnit
    {H : Type*} [Category* H] (G : DerivedCategory D ⥤ H) :
    (F.rightDerivedFunctor ⋙ G).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorUnit G ≫ (associator _ _ _).hom)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  let e := isoWhiskerRight F.mapHomologicalComplexCompQIso G ≪≫ associator _ _ _
  have : IsLeftKanExtension _ e.hom :=
    (isPointwiseLeftKanExtensionOfIsoOfIsLocalization
      (HomologicalComplex.homotopyEquivalences C (.up ℤ)) e).isLeftKanExtension
  rw [isRightDerivedFunctor_iff_isLeftKanExtension,
    ← isLeftKanExtension_iff_postcompose e.hom Q (quotientCompQhIso C)
      (whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom) _
      (by ext; simp [rightDerivedFunctorUnit, e]),
    ← isRightDerivedFunctor_iff_isLeftKanExtension _ _ (HomotopyCategory.quasiIso C (.up ℤ))]
  infer_instance

/-- The comparison to the right derived functor of an exact functor recovers
the localization comparison on complexes. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorUnit_app_comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) :
    F.rightDerivedFunctorUnit.app K ≫ F.rightDerivedFunctorIsoMapDerivedCategory.hom.app (Q.obj K) =
      F.mapDerivedCategoryFactors.inv.app K := by
  rw [rightDerivedFunctorUnit_app, Category.assoc, Category.assoc,
    F.rightDerivedFunctorIsoMapDerivedCategory.hom.naturality,
    F.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app_assoc]
  rw [← cancel_epi (F.mapDerivedCategoryFactorsh.hom.app ((π C).obj K) ≫
    F.mapHomologicalComplexCompQIso.inv.app K)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  simp [mapDerivedCategoryFactorsh_hom_app]

/-- The right derived unit for the identity functor recovers the termwise
identity comparison after localization. -/
@[reassoc (attr := simp)]
lemma _root_.CochainComplex.rightDerivedFunctorUnit_app_comp_rightDerivedFunctorIdIso_hom_app
    (K : CochainComplex C ℤ) :
    (𝟭 C).rightDerivedFunctorUnit.app K ≫ (rightDerivedFunctorIdIso C).hom.app (Q.obj K) =
      Q.map ((mapHomologicalComplexIdIso C (.up ℤ)).hom.app K) := by
  simp [rightDerivedFunctorIdIso, mapDerivedCategoryIdIso_hom_app]

end CategoryTheory.Functor

namespace CategoryTheory.NatIso

open CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [TauCeti.HasKInjectiveResolutions C]
    {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Compatibility of the right derived comparison on complexes with an
isomorphism of additive functors. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorUnit_app_comp_rightDerivedFunctor_hom_app
    (e : F ≅ G) (K : CochainComplex C ℤ) :
    F.rightDerivedFunctorUnit.app K ≫ (rightDerivedFunctor e).hom.app (Q.obj K) =
      Q.map ((mapHomologicalComplex e (.up ℤ)).hom.app K) ≫ G.rightDerivedFunctorUnit.app K := by
  rw [rightDerivedFunctorUnit_app, Category.assoc, Category.assoc,
    (rightDerivedFunctor e).hom.naturality, comp_rightDerivedFunctor_hom_app_assoc,
    rightDerivedFunctorUnit_app]
  have h (H : C ⥤ D) [H.Additive] :
      (H.mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := rfl
  simp [h]
  rfl

end CategoryTheory.NatIso
