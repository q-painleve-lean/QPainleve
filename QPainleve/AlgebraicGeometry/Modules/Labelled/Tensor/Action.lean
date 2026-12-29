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

local instance tensorRight_preservesImageSubobjects {Y : J ⥤ Scheme.{u}}
    (Z : (overDiagram Y).obj i) : (tensorRight Z).PreservesImageSubobjects :=
  inferInstanceAs (tensorRight (show (Y.obj i.as.unop).Modules from Z)).PreservesImageSubobjects

/-- Tensor labelled modules by lines in a single fibre. -/
abbrev labelledLineTensor (i : LocallyDiscrete Jᵒᵖ) := A.labelledTensor I G (linesOn X) i

/-- The action in a fibre takes the tensor product with the underlying module of the line. -/
@[simp] theorem labelledLineTensor_obj
    (x : Mod.Labelled I G (A.obj i).X × Core (InvertibleSheaf (X.obj i.as.unop))) :
    (A.labelledLineTensor I G i).obj x =
      (tensorBy (A := (A.obj i).X) x.2.of.obj).obj x.1 := by rfl

/-- The underlying map tensors the given module and line maps. -/
@[simp] theorem labelledLineTensor_map_iso_hom_hom
    {x y : Mod.Labelled I G (A.obj i).X × Core (InvertibleSheaf (X.obj i.as.unop))} (g : x ⟶ y) :
    ((A.labelledLineTensor I G i).map g).iso.hom.hom = g.1.iso.hom.hom ⊗ₘ g.2.iso.hom.hom :=
  A.labelledTensor_map_iso_hom_hom I G (linesOn X) g

/-- Tensor labelled modules by lines throughout a diagram of schemes. -/
@[expose] def labelledLineAction :
    pointwiseProd (A.labelled I G) (linesOn X).fullsubcategory.core ⟶ A.labelled I G :=
  A.labelledTensorAction I G (linesOn X)

@[simp] theorem labelledLineAction_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((A.labelledLineAction I G).app i).toFunctor = A.labelledLineTensor I G i := by rfl

/-- The comparison on underlying modules is the tensorator of pullback. -/
@[simp] theorem labelledLineAction_naturality_hom_app_iso_hom_hom (a : i ⟶ j)
    (x : Mod.Labelled I G (A.obj i).X × Core (InvertibleSheaf (X.obj i.as.unop))) :
    (((A.labelledLineAction I G).naturality a).hom.toNatTrans.app x).iso.hom.hom =
      μ ((overDiagram X).map a).toFunctor x.1.W.X x.2.of.obj :=
  A.labelledTensorIso_hom_iso_hom_hom I G (linesOn X) a x

/-- The inverse comparison on underlying modules is the inverse tensorator of pullback. -/
@[simp] theorem labelledLineAction_naturality_inv_app_iso_hom_hom (a : i ⟶ j)
    (x : Mod.Labelled I G (A.obj i).X × Core (InvertibleSheaf (X.obj i.as.unop))) :
    (((A.labelledLineAction I G).naturality a).inv.toNatTrans.app x).iso.hom.hom =
      Functor.OplaxMonoidal.δ ((overDiagram X).map a).toFunctor x.1.W.X x.2.of.obj :=
  A.labelledTensorIso_inv_iso_hom_hom I G (linesOn X) a x

end CategoryTheory.Pseudofunctor.MonoidFamily
