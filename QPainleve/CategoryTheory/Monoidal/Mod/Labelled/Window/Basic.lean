/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.Order.Bounds.OrderIso

/-! # Evaluation of labelled modules at one window -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
    [WellPowered.{v} C] [Limits.HasWidePullbacks.{v} C]
    {I G : Type*} {A : C} [MonObj A]

local notation "F" => Mod.Labelled I G A

/-- The intersection of the subobjects selected by one index at each label. -/
def window (V : F) (t : I → G) : Subobject V.W.X :=
  ⨅ i, V.step i (t i)

theorem window_eq_iInf (V : F) (t : I → G) :
    window V t = ⨅ i, V.step i (t i) := by rfl

/-- Morphisms carry recomputed intersections onto the corresponding intersections. -/
theorem map_window {V W : F} (f : V ⟶ W) (t : I → G) :
    Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso f.iso) (window V t) =
      window W t := by
  let e := Subobject.mapIsoToOrderIso ((Mod.forget A).mapIso f.iso)
  have h := e.isGLB_image'.mpr ((Subobject.completeSemilatticeInf.{v} (B := V.W.X)).isGLB_sInf
    (Set.range fun i ↦ V.step i (t i)))
  have he : e ∘ (fun i ↦ V.step i (t i)) = fun i ↦ W.step i (t i) :=
    funext fun i ↦ f.map_step i (t i)
  erw [← Set.range_comp, he] at h
  exact h.unique ((Subobject.completeSemilatticeInf.{v} (B := W.W.X)).isGLB_sInf _)

end CategoryTheory.Mod.Labelled

namespace CategoryTheory.Mod.Labelled.Restricted

variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
    [WellPowered.{v} C] [Limits.HasWidePullbacks.{v} C]
    {I G : Type*} {A : C} [MonObj A]
    {P : ObjectProperty (Mod.Labelled I G A)}

/-- Evaluate a labelled window after forgetting the filtering conditions. -/
abbrev window (V : P.FullSubcategory) (t : I → G) : Subobject V.obj.W.X :=
  V.obj.window t

theorem window_eq_iInf (V : P.FullSubcategory) (t : I → G) :
    window V t = ⨅ i, V.obj.step i (t i) :=
  Mod.Labelled.window_eq_iInf V.obj t

end CategoryTheory.Mod.Labelled.Restricted
