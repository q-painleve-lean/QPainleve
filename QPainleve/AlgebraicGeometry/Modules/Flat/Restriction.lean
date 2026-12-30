/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-! # Restriction of flatness over a base to open subschemes -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {M : X.Modules}

/-- Flatness over the base is preserved on every open subscheme of the source. -/
theorem IsFlatOver.restrict (h : M.IsFlatOver f) (i : Y ⟶ X) [IsOpenImmersion i] :
    (M.restrict i).IsFlatOver (i ≫ f) := isFlatOver_iff.mpr fun y ↦ by
  let : Module (S.presheaf.stalk (f (i y))) (M.presheaf.stalk (i y)) :=
    Module.compHom _ (f.stalkMap (i y)).hom
  let : Module (S.presheaf.stalk (f (i y))) ((M.restrict i).presheaf.stalk y) :=
    Module.compHom _ ((i ≫ f).stalkMap y).hom
  have := isFlatOver_iff.mp h (i y)
  change Module.Flat (S.presheaf.stalk (f (i y))) ((M.restrict i).presheaf.stalk y)
  refine Module.Flat.of_linearEquiv
    (show (M.restrict i).presheaf.stalk y ≃ₗ[S.presheaf.stalk (f (i y))] M.presheaf.stalk (i y)
      from (restrictStalkAddEquiv i M y).toLinearEquiv ?_)
  intro r m
  change restrictStalkAddEquiv i M y (((i ≫ f).stalkMap y) r • m) =
    f.stalkMap (i y) r • restrictStalkAddEquiv i M y m
  rw [Scheme.Hom.stalkMap_comp]
  exact restrictStalkAddEquiv_stalkMap_smul i M y _ _

end AlgebraicGeometry.Scheme.Modules
