/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Tensor

/-! # Restriction of a tensor product -/

public noncomputable section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

variable {N : X.Modules} {P : Y.Modules} (e : N.restrict j ≅ P)

/-- Restricting a tensor product and identifying the restricted right factor via `e`. -/
def tensorRightRestrictIsoOfIso :
    tensorRight N ⋙ restrictFunctor j ≅ restrictFunctor j ⋙ tensorRight P :=
  tensorRightRestrictIso j N ≪≫ Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso e)

@[reassoc, simp]
lemma tensorRightRestrictIsoOfIso_hom_app (F : X.Modules) :
    (tensorRightRestrictIsoOfIso j e).hom.app F =
      (tensorRightRestrictIso j N).hom.app F ≫ F.restrict j ◁ e.hom := by
  rfl

@[reassoc, simp]
lemma tensorRightRestrictIsoOfIso_inv_app (F : X.Modules) :
    (tensorRightRestrictIsoOfIso j e).inv.app F =
      F.restrict j ◁ e.inv ≫ (tensorRightRestrictIso j N).inv.app F := by
  rfl

end AlgebraicGeometry.Scheme.Modules
