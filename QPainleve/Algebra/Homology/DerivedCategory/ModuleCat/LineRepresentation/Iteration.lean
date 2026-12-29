/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.BaseChange
public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Iteration

/-!
# Identity and iterated base change of derived line representations

The direct and iterated changes of base are compared on the groupoid
of representations. On the surviving modules the comparison is obtained
by associativity of tensor products and homology of a single object.
-/

public noncomputable section

open CategoryTheory TauCeti ModuleCat
open Algebra.IsPushout

universe u w w' w₁ w₂

namespace DerivedCategory

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} S)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
  (j : ℤ)

local notation "D" => ObjectProperty.FullSubcategory (lineRepresentationProperty R A j)
local notation "I" => ObjectProperty.ι (lineRepresentationProperty R A j)
local notation "H" => homologyFunctor (ModuleCat A) j
local notation "E" => lineRepresentationEquiv R A j
local notation "V" => lineRepresentationBaseChange R A S B j

/-- The identity base change is naturally isomorphic to the identity
of the derived representation groupoid. -/
def lineRepresentationBaseChangeId :
    lineRepresentationBaseChange R A R A j ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (lineRepresentationBaseChange R A R A j) (E).counitIso.symm ≪≫
    Functor.isoWhiskerRight (lineRepresentationBaseChangeInverseIso R A R A j) (E).functor ≪≫
    Functor.isoWhiskerLeft (E).inverse
      (Functor.isoWhiskerRight (linePairBaseChangeId R A) (E).functor) ≪≫ (E).counitIso

universe w₃ w₄

variable (T C : Type u) [CommRing T] [CommRing C] [Algebra R T] [Algebra S T]
  [Algebra R C] [Algebra S C] [Algebra A C] [Algebra B C] [Algebra T C]
  [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
  [IsScalarTower S B C] [IsScalarTower S T C] [Algebra.IsPushout S B T C]
  [Algebra.IsPushout R A T C]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} T)] [HasDerivedCategory.{w₄} (ModuleCat.{u} C)]

local notation "V₂" => lineRepresentationBaseChange S B T C j
local notation "W" => lineRepresentationBaseChange R A T C j
local notation "I₂" => ObjectProperty.ι (lineRepresentationProperty T C j)
local notation "J₂" => singleFunctor (ModuleCat C) j
local notation "Q₂" => ModuleCat.extendScalars (algebraMap B C)

private def iteratedComparison : W ⋙ I₂ ≅ V ⋙ V₂ ⋙ I₂ :=
  lineRepresentationBaseChangeCompιIso R A T C j ≪≫
    Functor.isoWhiskerLeft (I ⋙ (H).core) (Functor.isoWhiskerRight
      (extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq A B C)).core (J₂).core) ≪≫
    Functor.isoWhiskerRight (lineRepresentationBaseChangeHomologyIso R A S B j).symm
      ((Q₂).core ⋙ (J₂).core) ≪≫
    Functor.isoWhiskerLeft V (lineRepresentationBaseChangeCompιIso S B T C j).symm

/-- Composition of arbitrary changes of base agrees naturally with the
direct change of base. -/
def lineRepresentationBaseChangeComp : W ≅ V ⋙ V₂ :=
  ((lineRepresentationProperty T C j).fullyFaithfulι.whiskeringRight D).preimageIso
    (iteratedComparison R A S B j T C)

@[simp] theorem lineRepresentationBaseChangeComp_hom_app_hom (K : D) :
    ((lineRepresentationBaseChangeComp R A S B j T C).hom.app K).hom =
      eqToHom (lineRepresentationBaseChange_obj_obj R A T C j K) ≫
        (J₂).core.map ((extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq A B C)).core.hom.app
          ((H).core.obj K.obj)) ≫
        (J₂).core.map ((Q₂).core.map
          ((lineRepresentationBaseChangeHomologyIso R A S B j).inv.app K)) ≫
        eqToHom (lineRepresentationBaseChange_obj_obj S B T C j ((V).obj K)).symm := by
  let t := (lineRepresentationProperty T C j).fullyFaithfulι.whiskeringRight D
  have he := congrArg (fun a ↦ a.app K) (t.map_preimage (X := W) (Y := V ⋙ V₂)
    (iteratedComparison R A S B j T C).hom)
  refine he.trans ?_
  simp only [iteratedComparison, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Iso.symm_hom, lineRepresentationBaseChangeCompιIso_hom_app,
    lineRepresentationBaseChangeCompιIso_inv_app]
  rfl

@[simp] theorem lineRepresentationBaseChangeComp_inv_app_hom (K : D) :
    ((lineRepresentationBaseChangeComp R A S B j T C).inv.app K).hom =
      ((eqToHom (lineRepresentationBaseChange_obj_obj S B T C j ((V).obj K)) ≫
        (J₂).core.map ((Q₂).core.map
          ((lineRepresentationBaseChangeHomologyIso R A S B j).hom.app K))) ≫
        (J₂).core.map ((extendScalarsComp' _ _ _ (IsScalarTower.algebraMap_eq A B C)).core.inv.app
          ((H).core.obj K.obj))) ≫
        eqToHom (lineRepresentationBaseChange_obj_obj R A T C j K).symm := by
  let t := (lineRepresentationProperty T C j).fullyFaithfulι.whiskeringRight D
  have he := congrArg (fun a ↦ a.app K) (t.map_preimage (X := V ⋙ V₂) (Y := W)
    (iteratedComparison R A S B j T C).inv)
  refine he.trans ?_
  simp only [iteratedComparison, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Iso.symm_inv, lineRepresentationBaseChangeCompιIso_inv_app,
    lineRepresentationBaseChangeCompιIso_hom_app]
  rfl

@[simp] theorem lineRepresentationBaseChangeId_hom_app (K : D) :
    (lineRepresentationBaseChangeId R A j).hom.app K =
      (E).counitIso.inv.app ((lineRepresentationBaseChange R A R A j).obj K) ≫
        (E).functor.map ((lineRepresentationBaseChangeInverseIso R A R A j).hom.app K) ≫
        (E).functor.map ((linePairBaseChangeId R A).hom.app ((E).inverse.obj K)) ≫
        (E).counitIso.hom.app K := by rfl

@[simp] theorem lineRepresentationBaseChangeId_inv_app (K : D) :
    (lineRepresentationBaseChangeId R A j).inv.app K =
      (((E).counitIso.inv.app K ≫
        (E).functor.map ((linePairBaseChangeId R A).inv.app ((E).inverse.obj K))) ≫
        (E).functor.map ((lineRepresentationBaseChangeInverseIso R A R A j).inv.app K)) ≫
        (E).counitIso.hom.app ((lineRepresentationBaseChange R A R A j).obj K) := by rfl

end DerivedCategory
