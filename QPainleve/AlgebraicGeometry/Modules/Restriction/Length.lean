/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-! # Stalk length under open restriction -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Pullback along an open immersion preserves stalk lengths, including infinite lengths. -/
@[simp]
theorem length_stalk_pullback_of_isOpenImmersion {U X : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] (M : X.Modules) (x : U) :
    Module.length (U.presheaf.stalk x) (((pullback j).obj M).presheaf.stalk x) =
      Module.length (X.presheaf.stalk (j x)) (M.presheaf.stalk (j x)) := by
  let e : (((pullback j).obj M).presheaf.stalk x) ≃ₗ[U.presheaf.stalk x]
      (M.restrict j).presheaf.stalk x :=
    _root_.PresheafOfModules.stalkLinearEquivCommRing x
      ((toPresheafOfModules U).mapIso ((restrictFunctorIsoPullback j).app M).symm)
  let : Algebra (U.presheaf.stalk x) (X.presheaf.stalk (j x)) :=
    (inv (j.stalkMap x)).hom.toAlgebra
  let : Module (U.presheaf.stalk x) (M.presheaf.stalk (j x)) :=
    Module.compHom _ (inv (j.stalkMap x)).hom
  have : IsScalarTower (U.presheaf.stalk x) (X.presheaf.stalk (j x)) (M.presheaf.stalk (j x)) :=
    IsScalarTower.of_compHom _ _ _
  refine (e.trans (restrictStalkLinearEquiv j M x)).length_eq.trans
    (Module.length_eq_of_surjective ?_)
  exact fun r ↦ ⟨j.stalkMap x r, IsIso.hom_inv_id_apply (j.stalkMap x) r⟩

end AlgebraicGeometry.Scheme.Modules
