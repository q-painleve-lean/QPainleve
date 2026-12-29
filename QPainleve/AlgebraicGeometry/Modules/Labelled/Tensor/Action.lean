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

universe u v w

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {J : Type*} [Category* J] {X : J ⥤ Scheme.{max v w}}
    (A : MonoidFamily (overDiagram X)) (I : Type v) (G : Type w) {i j : LocallyDiscrete Jᵒᵖ}

scoped instance tensorRight_preservesImageSubobjects {Y : J ⥤ Scheme.{u}}
    (Z : (overDiagram Y).obj i) : (tensorRight Z).PreservesImageSubobjects :=
  inferInstanceAs (tensorRight (show (Y.obj i.as.unop).Modules from Z)).PreservesImageSubobjects

/-- Tensor labelled modules by lines throughout a diagram of schemes. -/
abbrev labelledLineAction :
    pointwiseProd (A.labelled I G) (linesOn X).fullsubcategory.core ⟶ A.labelled I G :=
  A.labelledTensorAction I G (linesOn X)

theorem labelledLineAction_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((A.labelledLineAction I G).app i).toFunctor = A.labelledTensor I G (linesOn X) i :=
  A.labelledTensorAction_app_toFunctor I G (linesOn X) i

end CategoryTheory.Pseudofunctor.MonoidFamily
