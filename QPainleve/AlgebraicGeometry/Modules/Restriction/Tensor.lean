/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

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
def tensorRightRestrictIso :
    tensorRight N ⋙ restrictFunctor j ≅ restrictFunctor j ⋙ tensorRight P :=
  let a := restrictFunctorIsoPullback j
  Functor.isoWhiskerLeft _ a ≪≫
    (Functor.Monoidal.commTensorRight (Scheme.Modules.pullback j) N).symm ≪≫
    Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso (a.symm.app N ≪≫ e)) ≪≫
    Functor.isoWhiskerRight a.symm _

@[reassoc, simp]
lemma tensorRightRestrictIso_hom_app (F : X.Modules) :
    (tensorRightRestrictIso j e).hom.app F =
      (restrictFunctorIsoPullback j).hom.app (F ⊗ N) ≫
        (Functor.Monoidal.μIso (Scheme.Modules.pullback j) F N).inv ≫
        (Scheme.Modules.pullback j).obj F ◁ (restrictFunctorIsoPullback j).inv.app N ≫
        (Scheme.Modules.pullback j).obj F ◁ e.hom ≫
        (restrictFunctorIsoPullback j).inv.app F ▷ P := by
  simp [tensorRightRestrictIso, Functor.Monoidal.commTensorRight]

end AlgebraicGeometry.Scheme.Modules
