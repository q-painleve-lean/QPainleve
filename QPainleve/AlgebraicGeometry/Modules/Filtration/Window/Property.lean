/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Window
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Functor

/-! # A single universal intersection in a diagram of labelled modules -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I G : Type*}
    (t : I → G) (r : ℤ)

/-- A single selected intersection, with its universal comparison.
This puts no rank condition on any other choice of steps. -/
@[expose] def windowProperty : (A.labelled I G).ObjectProperty where
  prop _ M := Window r (fun i ↦ M.step i (t i))

@[simp] theorem windowProperty_iff (X : LocallyDiscrete Cᵒᵖ)
    (M : Labelled I G (A.obj X).X) :
    (windowProperty A t r).prop X M ↔ Window r (fun i ↦ M.step i (t i)) := Iff.rfl

instance windowProperty_closedUnderIsomorphisms :
    (windowProperty A t r).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms X := by
    constructor
    intro M N e h
    let a := (Mod.forget _).mapIso e.hom.iso
    have H := Window.mapIso a ((windowProperty_iff A t r X M).mp h)
    have he : (fun i ↦ Subobject.mapIsoToOrderIso a (M.step i (t i))) =
        fun i ↦ N.step i (t i) := funext fun i ↦ e.hom.map_step i (t i)
    erw [he] at H
    exact H

theorem labelledMap_step_pulled {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (M : Labelled I G (A.obj X).X) (i : I) (k : G) :
    ((A.labelledMap I G f).obj M).step i k = pulled (S.map f.as.unop) (M.step i k) := by
  exact (A.labelledMap_obj_step f M i k).trans
    (pulled_eq_imageSubobject (S.map f.as.unop) (M.step i k)).symm

instance windowProperty_closedUnderMapObj : (windowProperty A t r).IsClosedUnderMapObj where
  map_obj {X _ M} h f := by
    change Window r (fun i ↦ ((A.labelledMap I G f).obj M).step i (t i))
    rw [show (fun i ↦ ((A.labelledMap I G f).obj M).step i (t i)) =
      (fun i ↦ pulled (S.map f.as.unop) (M.step i (t i))) from
        funext fun i ↦ labelledMap_step_pulled A f M i (t i)]
    exact ((windowProperty_iff A t r X M).mp h).baseChange _

end AlgebraicGeometry.Scheme.Modules.Filtration
