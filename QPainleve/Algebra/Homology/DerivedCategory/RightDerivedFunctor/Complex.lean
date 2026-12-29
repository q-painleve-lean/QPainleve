/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.KanExtension.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-! # The right derived functor as an absolute derived functor on complexes

The K-injective construction gives a comparison on the homotopy category.
Transport it to complexes so that it can be paired with a left derived functor
constructed using a derivability structure on complexes.
-/

public noncomputable section

open CategoryTheory DerivedCategory

universe w w'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [TauCeti.HasKInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive]

local notation "π" C:arg => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Fh" => F.mapHomotopyCategory (ComplexShape.up ℤ)

/-- Apply the functor termwise and localize, or first pass to the homotopy category. -/
def mapHomologicalComplexCompQIso :
    (Fc) ⋙ Q ≅ (π C) ⋙ (Fh) ⋙ Qh :=
  isoWhiskerLeft _ (quotientCompQhIso D).symm ≪≫ (associator _ _ _).symm ≪≫
    isoWhiskerRight (F.mapHomotopyCategoryFactors _).symm _ ≪≫ associator _ _ _

/-- The comparison from termwise application to the right derived functor. -/
def rightDerivedFunctorUnit :
    (Fc) ⋙ Q ⟶ Q ⋙ F.rightDerivedFunctor :=
  F.mapHomologicalComplexCompQIso.hom ≫ whiskerLeft (π C) F.rightDerivedFunctorUnith ≫
    (associator _ _ _).inv ≫ whiskerRight (quotientCompQhIso C).hom _

instance : F.rightDerivedFunctor.IsRightDerivedFunctor F.rightDerivedFunctorUnit
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  rw [isRightDerivedFunctor_iff_isLeftKanExtension, rightDerivedFunctorUnit,
    ← isLeftKanExtension_iff_of_fullyFaithful_whiskeringLeft F.rightDerivedFunctorUnith _
      F.mapHomologicalComplexCompQIso (quotientCompQhIso C) rfl]
  rw [← isRightDerivedFunctor_iff_isLeftKanExtension _ _ (HomotopyCategory.quasiIso C (.up ℤ))]
  infer_instance

instance isRightDerivedFunctor_comp_of_rightDerivedFunctorUnit
    {H : Type*} [Category* H] (G : DerivedCategory D ⥤ H) :
    (F.rightDerivedFunctor ⋙ G).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorUnit G ≫ (associator _ _ _).hom)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  let e := isoWhiskerRight F.mapHomologicalComplexCompQIso G ≪≫ associator _ _ _
  rw [isRightDerivedFunctor_iff_isLeftKanExtension,
    ← isLeftKanExtension_iff_of_fullyFaithful_whiskeringLeft
      (whiskerRight F.rightDerivedFunctorUnith G ≫ (associator _ _ _).hom) _
        e (quotientCompQhIso C) (by ext; simp [rightDerivedFunctorUnit, e]),
    ← isRightDerivedFunctor_iff_isLeftKanExtension _ _ (HomotopyCategory.quasiIso C (.up ℤ))]
  infer_instance

end CategoryTheory.Functor
