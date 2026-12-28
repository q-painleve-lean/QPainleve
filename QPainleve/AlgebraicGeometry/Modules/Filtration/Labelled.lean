/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image
public import QPainleve.AlgebraicGeometry.Modules.Filtration.BaseChange

/-!
# Images of labelled modules on schemes
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G : Type*}
    (f : T ⟶ Y)

/-- The categorical image construction agrees with pullback by image. -/
theorem pullback_imageStep {M : Y.Modules} (U : Subobject M) :
    (pullback f).imageStep U = pulled f U := (pulled_eq_imageSubobject f U).symm

/-- Transporting by images agrees with pullback of a labelled module. -/
theorem mapLabelled_pullback_obj (M : Labelled I G A) :
    ((pullback f).mapLabelled.obj M) = (pullLabelled f).obj M :=
  congrArg (Labelled.mk (((pullback f).mapMod A).obj M.W))
    (funext fun i ↦ funext fun n ↦ pullback_imageStep f (M.step i n))

end AlgebraicGeometry.Scheme.Modules.Filtration
