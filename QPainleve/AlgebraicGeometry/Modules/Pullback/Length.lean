/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Length.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Stalk length under pullback along a stalk isomorphism -/

public section

open CategoryTheory TauCeti.SheafOfModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- An isomorphism on local rings preserves stalk lengths under pullback,
including infinite lengths. -/
@[simp]
theorem length_stalk_pullback_of_isIso_stalkMap {U X : Scheme.{u}}
    (j : U ⟶ X) (M : X.Modules) (x : U) [IsIso (j.stalkMap x)] :
    Module.length (U.presheaf.stalk x) (((pullback j).obj M).presheaf.stalk x) =
      Module.length (X.presheaf.stalk (j x)) (M.presheaf.stalk (j x)) := by
  let := stalkAlgebra j.toRingCatSheafHom x
  have h : Function.Bijective (ringStalkMap j.toRingCatSheafHom x).hom := by
    rw [j.ringStalkMap_toRingCatSheafHom]
    exact ConcreteCategory.bijective_of_isIso (j.stalkMap x)
  exact (pullbackStalkEquiv j.toRingCatSheafHom M x).symm.length_eq.trans
    (Module.length_tensorProduct_of_bijective h)

end AlgebraicGeometry.Scheme.Modules
