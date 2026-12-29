/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.LinearStalk
public import TauCeti.AlgebraicGeometry.Modules.Stalk

/-! # The exact stalk functor with values in modules over the local ring -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X)

/-- The stalk functor retaining the action of the local ring. -/
abbrev linearStalkFunctor : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  SheafOfModules.stalkFunctor X.sheaf x

instance : (linearStalkFunctor x).Additive :=
  SheafOfModules.additive_stalkFunctor X.sheaf x

instance : PreservesFiniteLimits (linearStalkFunctor x) :=
  SheafOfModules.preservesFiniteLimits_stalkFunctor X.sheaf x

instance {J : Type*} [Category* J] [HasColimitsOfShape J AddCommGrpCat.{u}] :
    PreservesColimitsOfShape J (linearStalkFunctor x) :=
  SheafOfModules.preservesColimitsOfShape_stalkFunctor X.sheaf x

instance : PreservesColimits (linearStalkFunctor x) where

/-- The stalk functor uses the natural module structure on the abelian stalk. -/
theorem linearStalkFunctor_obj (M : X.Modules) :
    (linearStalkFunctor x).obj M = ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  rfl

/-- On morphisms the linear stalk functor is the induced map of stalk modules. -/
@[simp]
theorem linearStalkFunctor_map_hom {M N : X.Modules} (f : M ⟶ N) :
    ((linearStalkFunctor x).map f).hom = f.stalkₗ x :=
  (f.stalkₗ_eq_stalkMapCommRing x).symm

/-- The stalk map of a difference is the difference of the stalk maps. -/
@[simp] theorem Hom.stalkₗ_sub {M N : X.Modules} (φ ψ : M ⟶ N) (x : X) :
    (φ - ψ).stalkₗ x = φ.stalkₗ x - ψ.stalkₗ x := by
  rw [← linearStalkFunctor_map_hom, Functor.map_sub, ModuleCat.hom_sub,
    linearStalkFunctor_map_hom, linearStalkFunctor_map_hom]
  rfl

end AlgebraicGeometry.Scheme.Modules
