/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Tensor
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible

/-! # The action of lines on labelled modules over a diagram of schemes -/

public noncomputable section

open CategoryTheory MonoidalCategory Mod.Labelled Functor.LaxMonoidal
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {J : Type*} [Category* J] {i : LocallyDiscrete Jᵒᵖ}

scoped instance tensorRight_preservesImageSubobjects {Y : J ⥤ Scheme.{u}}
    (Z : (overDiagram Y).obj i) : (tensorRight Z).PreservesImageSubobjects :=
  inferInstanceAs (tensorRight (show (Y.obj i.as.unop).Modules from Z)).PreservesImageSubobjects

end CategoryTheory.Pseudofunctor.MonoidFamily
