/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-! # Faithful flatness of the stalk algebra used for pullback -/

public section

open CategoryTheory TauCeti.SheafOfModules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A flat map on scheme stalks induces a faithfully flat algebra on the
stalks of the underlying ring sheaves. -/
theorem faithfullyFlat_ringStalkMap {X Y : Scheme.{u}} (p : Y ⟶ X) (y : Y)
    (hp : (p.stalkMap y).hom.Flat) :
    (ringStalkMap p.toRingCatSheafHom y).hom.FaithfullyFlat := by
  rw [ringStalkMap_toRingCatSheafHom]
  exact p.faithfullyFlat_stalkMap y hp

end AlgebraicGeometry.Scheme.Hom
