/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # The pullback adjunction along a composite of scheme morphisms -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y Z : Scheme.{u}}

/-- The pullback adjunction unit for a morphism factored as `f ≫ g` is the composite
of the two units, transported along the specified equality of scheme morphisms. -/
@[reassoc]
theorem unit_comp_pushforward_map_pullbackComp_inv_app_of_eq
    (f : Z ⟶ Y) (g : Y ⟶ X) {i : Z ⟶ X}
    (w : f ≫ g = i) (M : X.Modules) :
    (pullbackPushforwardAdjunction i).unit.app M ≫
      (pushforward i).map (((pullbackCongr w).inv.app M) ≫ (pullbackComp f g).inv.app M) ≫
      (pushforwardCongr w).inv.app _ =
    (pullbackPushforwardAdjunction g).unit.app M ≫
      (pushforward g).map ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
      (pushforwardComp f g).hom.app _ := by
  subst i
  simpa using unit_comp_pushforward_map_pullbackComp_inv_app f g M

end AlgebraicGeometry.Scheme.Modules
