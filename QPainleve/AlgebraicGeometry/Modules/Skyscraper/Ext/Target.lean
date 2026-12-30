/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Linear
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ResidueField
public import TauCeti.Algebra.Homology.Ext.Map.Adjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-! # Computing Ext into a skyscraper by taking stalks -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "P" => (skyscraperResidueField p)

/-- Ext with values in the residue field skyscraper is computed at the given point,
which need not be closed. -/
theorem mapExt_linearStalkFunctor_bijective_to_skyscraperResidueField (M : X.Modules)
    (n : ℕ) :
    Function.Bijective ((linearStalkFunctor p).mapExtAddHom.{u, u} M P n) := by
  let V := (ModuleCat.restrictScalars (IsLocalRing.residue R)).obj
    (ModuleCat.of (X.residueField p) (X.residueField p))
  let adj := linearStalkSkyscraperAdjunction p
  let e : P ≅ (linearSkyscraperFunctor p).obj V :=
    skyscraperResidueFieldIsoSkyscraper p ≪≫
      eqToIso (SheafOfModules.skyscraperFunctor_obj X.sheaf p V).symm
  have : IsIso (adj.unit.app P) :=
    (SheafOfModules.stalkSkyscraperAdjunction X.sheaf p).isIso_unit_app_of_iso e
  exact adj.mapExt_bijective_of_isIso_unit_app M P n

end AlgebraicGeometry.Scheme.Modules
