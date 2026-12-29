/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Section

/-! # Restriction of a derived twist -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

variable {Y : Scheme.{u}} [HasDerivedCategory.{w} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j]
  {L : InvertibleSheaf X} {M : InvertibleSheaf Y} (e : L.obj.restrict j ≅ M.obj)

/-- Restricting the twist by a line bundle is twisting by its restriction,
presented by any isomorphic line bundle on the open. -/
def derivedTensorRightRestrictIso :
    derivedTensorRight L ⋙ j.derivedRestrict ≅ j.derivedRestrict ⋙ derivedTensorRight M := by
  let a := restrictFunctorIsoPullback j
  let b := (a.symm.app L.obj) ≪≫ e
  let d : tensorRight L.obj ⋙ restrictFunctor j ≅ restrictFunctor j ⋙ tensorRight M.obj :=
    Functor.isoWhiskerLeft _ a ≪≫
      (Functor.Monoidal.commTensorRight (Scheme.Modules.pullback j) L.obj).symm ≪≫
      Functor.isoWhiskerLeft _ ((tensoringRight _).mapIso b) ≪≫ Functor.isoWhiskerRight a.symm _
  exact Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory d ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

end AlgebraicGeometry.Scheme.Modules
