/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Restriction.LinearStalk
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict

/-! # Derived linear stalks under open restriction -/

public section

open CategoryTheory DerivedCategory

universe u w w' w'' w'''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- Taking the derived stalk after an open restriction amounts to transporting the
original derived stalk across the isomorphism of local rings. -/
noncomputable def derivedRestrictLinearStalkIso [HasDerivedCategory.{w'} Y.Modules]
    (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    [HasDerivedCategory.{w''} (ModuleCat.{u} (X.presheaf.stalk (j y)))]
    [HasDerivedCategory.{w'''} (ModuleCat.{u} (Y.presheaf.stalk y))] :
    j.derivedRestrict ⋙ (linearStalkFunctor y).mapDerivedCategory ≅
      (linearStalkFunctor (j y)).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars (inv (j.stalkMap y)).hom).mapDerivedCategory :=
  (restrictFunctor j).mapDerivedCategoryCompIso _ ≪≫
    NatIso.mapDerivedCategory (restrictLinearStalkNatIso j y) ≪≫
      ((linearStalkFunctor (j y)).mapDerivedCategoryCompIso _).symm

variable [HasDerivedCategory.{w'} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
  [HasDerivedCategory.{w''} (ModuleCat.{u} (X.presheaf.stalk (j y)))]
  [HasDerivedCategory.{w'''} (ModuleCat.{u} (Y.presheaf.stalk y))]

local notation "res" =>
  ModuleCat.restrictScalars (CommRingCat.Hom.hom (inv (Scheme.Hom.stalkMap j y)))

/-- On a complex the comparison is induced by the termwise stalk isomorphism. -/
theorem derivedRestrictLinearStalkIso_hom_app_Q_obj (P : CochainComplex X.Modules ℤ) :
    (derivedRestrictLinearStalkIso j y).hom.app (Q.obj P) =
      (linearStalkFunctor y).mapDerivedCategory.map
          ((restrictFunctor j).mapDerivedCategoryFactors.hom.app P) ≫
        (linearStalkFunctor y).mapDerivedCategoryFactors.hom.app
          (((restrictFunctor j).mapHomologicalComplex _).obj P) ≫
        Q.map (((restrictLinearStalkNatIso j y).hom.mapHomologicalComplex (.up ℤ)).app P) ≫
        (res).mapDerivedCategoryFactors.inv.app
          (((linearStalkFunctor (j y)).mapHomologicalComplex _).obj P) ≫
        (res).mapDerivedCategory.map
          ((linearStalkFunctor (j y)).mapDerivedCategoryFactors.inv.app P) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (linearStalkFunctor (j y) ⋙ res)) (.up ℤ)).hom.app P = 𝟙 _ :=
    congr_app (NatTrans.mapHomologicalComplex_id (.up ℤ) _) P
  simp only [derivedRestrictLinearStalkIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    NatIso.mapDerivedCategory_hom]
  rw [← cancel_mono
    (((linearStalkFunctor (j y)).mapDerivedCategoryCompIso res).hom.app (Q.obj P))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  simp [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h]

/-- On a complex the inverse comparison is induced by the termwise stalk isomorphism. -/
theorem derivedRestrictLinearStalkIso_inv_app_Q_obj (P : CochainComplex X.Modules ℤ) :
    (derivedRestrictLinearStalkIso j y).inv.app (Q.obj P) =
      (res).mapDerivedCategory.map
          ((linearStalkFunctor (j y)).mapDerivedCategoryFactors.hom.app P) ≫
        (res).mapDerivedCategoryFactors.hom.app
          (((linearStalkFunctor (j y)).mapHomologicalComplex _).obj P) ≫
        Q.map (((restrictLinearStalkNatIso j y).inv.mapHomologicalComplex (.up ℤ)).app P) ≫
        (linearStalkFunctor y).mapDerivedCategoryFactors.inv.app
          (((restrictFunctor j).mapHomologicalComplex _).obj P) ≫
        (linearStalkFunctor y).mapDerivedCategory.map
          ((restrictFunctor j).mapDerivedCategoryFactors.inv.app P) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (restrictFunctor j ⋙ linearStalkFunctor y)) (.up ℤ)).hom.app P = 𝟙 _ :=
    congr_app (NatTrans.mapHomologicalComplex_id (.up ℤ) _) P
  simp only [derivedRestrictLinearStalkIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    NatIso.mapDerivedCategory_inv]
  rw [← cancel_mono
    (((restrictFunctor j).mapDerivedCategoryCompIso (linearStalkFunctor y)).hom.app (Q.obj P))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  simp [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, h]

end AlgebraicGeometry.Scheme.Modules
