/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.PullHom
public import QPainleve.AlgebraicGeometry.Modules.Descent.Overlap.Slice

/-! # Descent morphisms of labelled modules over a scheme -/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {B : Scheme.{max u v w}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {G : Type w} (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]

local notation "O" X:arg => LocallyDiscrete.mk (op X)
open Pseudofunctor.MonoidFamily

theorem labelled_mapsAgreeOnOverlaps {M N : P.Obj (O Y)}
    (a : (P.fullsubcategory.toDescentData f).obj M ⟶ (P.fullsubcategory.toDescentData f).obj N) :
    MapsAgreeOnOverlaps (fun i ↦ (f i).left) (M := M.obj.W.X) (N := N.obj.W.X)
      (fun i ↦ (a.hom i).hom.iso.hom.hom) := by
  refine (mapsAgreeOnOverlaps_of_descentHom f
    (forgetLabelsAndAction.{max u v w + 1} A P) a).changeObjects
    (forgetLabelsAndAction_obj.{max u v w + 1} A P M)
    (forgetLabelsAndAction_obj.{max u v w + 1} A P N) _ ?_
  exact fun i ↦ forgetLabelsAndAction_mapPullHom.{max u v w + 1} A P (a.hom i)

end AlgebraicGeometry.Scheme.Modules.Filtration
