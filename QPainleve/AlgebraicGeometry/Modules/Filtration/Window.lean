/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Window

/-! # Evaluation of labelled modules at one window -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

variable {Y : Scheme.{u}} {I G : Type*} {A : Y.Modules} [MonObj A]
    {P : ObjectProperty (Mod.Labelled I G A)}

local notation "F" => P.FullSubcategory

/-- The intersection at any index, including Euler characteristic zero. -/
def window (V : F) (t : I → G) : Subobject V.obj.W.X :=
  ⨅ i, V.obj.step i (t i)

theorem window_eq_iInf (V : F) (t : I → G) :
    window V t = ⨅ i, V.obj.step i (t i) := by rfl

/-- Morphisms carry recomputed intersections onto the corresponding intersections. -/
theorem map_window {V W : F} (f : V ⟶ W) (t : I → G) :
    Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso f.hom.iso) (window V t) =
      window W t := by
  erw [window, window, OrderIso.map_iInf]
  exact iInf_congr fun i ↦ f.hom.map_step i (t i)

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
