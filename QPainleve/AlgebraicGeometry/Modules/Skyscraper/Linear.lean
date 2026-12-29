/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Exact
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear

/-! # The linear stalk–skyscraper adjunction on a scheme -/

public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X)

local notation "Rx" => X.presheaf.stalk x

/-- The skyscraper functor on a scheme, retaining the action of the local ring. -/
abbrev linearSkyscraperFunctor : ModuleCat.{u} Rx ⥤ X.Modules :=
  SheafOfModules.skyscraperFunctor X.sheaf x

/-- Linear stalks are left adjoint to skyscraper sheaves on a scheme. -/
abbrev linearStalkSkyscraperAdjunction : linearStalkFunctor x ⊣ linearSkyscraperFunctor x :=
  SheafOfModules.stalkSkyscraperAdjunction X.sheaf x

instance : (linearSkyscraperFunctor x).IsRightAdjoint :=
  (linearStalkSkyscraperAdjunction x).isRightAdjoint

instance : PreservesFiniteColimits (linearSkyscraperFunctor x) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.skyscraperFunctor X.sheaf x))

instance : (linearSkyscraperFunctor x).Faithful :=
  inferInstanceAs (SheafOfModules.skyscraperFunctor X.sheaf x).Faithful

instance : (linearSkyscraperFunctor x).Full :=
  inferInstanceAs (SheafOfModules.skyscraperFunctor X.sheaf x).Full

end AlgebraicGeometry.Scheme.Modules
