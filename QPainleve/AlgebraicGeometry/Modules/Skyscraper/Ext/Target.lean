/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Linear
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

/-- With any skyscraper target, taking the stalk at its support point computes
Ext from arbitrary sheaves. The point need not be closed. -/
theorem mapExt_linearStalkFunctor_bijective_of_iso_skyscraper (M : X.Modules)
    {N : X.Modules} {V : Type u} [AddCommGroup V] [inst : Module R V]
    (e : N ≅ @TauCeti.SheafOfModules.skyscraper X X.sheaf p V _ inst) (n : ℕ) :
    Function.Bijective ((linearStalkFunctor p).mapExtAddHom.{u, u} M N n) := by
  let adj := linearStalkSkyscraperAdjunction p
  have : IsIso (adj.unit.app N) :=
    (SheafOfModules.stalkSkyscraperAdjunction X.sheaf p).isIso_unit_app_of_iso
      (X := ModuleCat.of R V) (e ≪≫
        eqToIso (SheafOfModules.skyscraperFunctor_obj X.sheaf p (ModuleCat.of R V)).symm)
  exact adj.mapExt_bijective_of_isIso_unit_app M N n

end AlgebraicGeometry.Scheme.Modules
