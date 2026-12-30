/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Tilde.DerivedGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage

/-! # Total direct image of associated sheaves on affine schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace AlgebraicGeometry.Scheme.Modules

variable {R S : CommRingCat.{u}} [HasDerivedCategory.{v} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w} (ModuleCat.{u} S)]
    [HasDerivedCategory.{v'} (Spec R).Modules] [HasDerivedCategory.{w'} (Spec S).Modules]
    (φ : R ⟶ S)

local notation "T" R:arg => Functor.mapDerivedCategory (tilde.functor R)
local notation "P" => Scheme.Hom.totalDirectImage (Spec.map φ)
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars (CommRingCat.Hom.hom φ))

private def tildeDirectImageComparison : U ⋙ T R ⟶ T S ⋙ P :=
  whiskerRight (whiskerRight (tildeDerivedAdjunction S).unit (U)) (T R) ≫
    whiskerRight (associator _ _ _).hom (T R) ≫
    whiskerRight (whiskerLeft (T S)
      (totalDirectImageCompDerivedModuleSpecΓFunctorIso φ).inv) (T R) ≫
    whiskerRight (associator _ _ _).inv (T R) ≫
    (associator _ _ _).hom ≫ whiskerLeft _ (tildeDerivedAdjunction R).counit

private instance : IsIso (tildeDirectImageComparison φ) := by
  have (K : DerivedCategory (ModuleCat.{u} S)) :
      IsIso ((tildeDirectImageComparison φ).app K) := by
    have := isIso_tildeDerivedAdjunction_counit_app
      ((Spec.map φ).totalDirectImage_mem_DQCoh (DQCoh.mapDerivedCategory_tildeFunctor_obj S K))
    simp only [tildeDirectImageComparison, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      Functor.comp_obj]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- On associated complexes, total direct image along a map of spectra is
restriction of scalars. This holds for unbounded module complexes. -/
def derivedRestrictScalarsCompTildeIso : U ⋙ T R ≅ T S ⋙ P :=
  asIso (tildeDirectImageComparison φ)

@[reassoc, simp]
theorem derivedRestrictScalarsCompTildeIso_hom_app (M : DerivedCategory (ModuleCat.{u} S)) :
    (derivedRestrictScalarsCompTildeIso φ).hom.app M =
      (T R).map ((U).map ((tildeDerivedAdjunction S).unit.app M)) ≫
        (T R).map ((totalDirectImageCompDerivedModuleSpecΓFunctorIso φ).inv.app ((T S).obj M)) ≫
        (tildeDerivedAdjunction R).counit.app ((P).obj ((T S).obj M)) := by
  simp [derivedRestrictScalarsCompTildeIso, tildeDirectImageComparison]

@[reassoc, simp]
theorem derivedRestrictScalarsCompTildeIso_inv_app (M : DerivedCategory (ModuleCat.{u} S)) :
    have := isIso_tildeDerivedAdjunction_counit_app
      ((Spec.map φ).totalDirectImage_mem_DQCoh (DQCoh.mapDerivedCategory_tildeFunctor_obj S M))
    (derivedRestrictScalarsCompTildeIso φ).inv.app M =
      inv ((tildeDerivedAdjunction R).counit.app ((P).obj ((T S).obj M))) ≫
        (T R).map ((totalDirectImageCompDerivedModuleSpecΓFunctorIso φ).hom.app ((T S).obj M)) ≫
        (T R).map ((U).map (inv ((tildeDerivedAdjunction S).unit.app M))) := by
  intro
  rw [← cancel_epi ((derivedRestrictScalarsCompTildeIso φ).hom.app M), Iso.hom_inv_id_app,
    derivedRestrictScalarsCompTildeIso_hom_app]
  simp

end AlgebraicGeometry.Scheme.Modules
