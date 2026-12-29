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

end AlgebraicGeometry.Scheme.Modules
