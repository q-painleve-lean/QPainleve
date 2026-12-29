/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Window
import all QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Basic

/-! # The common intersection of the integer steps under line twists -/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

namespace RayDiagram

open Mod.Labelled

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {I : Type*}
    {A : Y.Modules} [MonObj A] {n : I → ℕ} (M : RayDiagram n A) (c : I → ℤ)

local notation "R" => tensorRight L.obj

/-- Only the integer steps enter the intersection. In particular at the
zero cut this computes the common zero step, with no flag conditions. -/
theorem tensorBy_intersection :
    (⨅ i, filtration ((tensorBy L.obj).obj M) i (c i)) =
      Subobject.mk ((R).map (⨅ i, filtration M i (c i)).arrow) := by
  rw [show (⨅ i, filtration M i (c i)) = ⨅ i, M.step (.inl (i, c i)) () by
    simp only [filtration_def]]
  simp only [filtration_def]
  exact tensorBy_iInf_step (I := RayIndex n) (G := Unit) L.obj
    (fun i ↦ .inl (i, c i)) (fun _ ↦ ()) M

/-- Tensoring by a line commutes with the common intersection, without
a surjectivity or rank hypothesis on the diagonal. -/
def tensorLineIntersectionIso :
    (R).obj (⨅ i, filtration M i (c i) : Subobject M.W.X) ≅
      (⨅ i, filtration ((tensorBy L.obj).obj M) i (c i) :
        Subobject ((tensorBy L.obj).obj M).W.X) :=
  iInfStepTensorIso (I := RayIndex n) (G := Unit) L.obj
    (fun i ↦ .inl (i, c i)) (fun _ ↦ ()) M

@[reassoc (attr := simp)] theorem tensorLineIntersectionIso_hom_arrow :
    (tensorLineIntersectionIso L M c).hom ≫
      (⨅ i, filtration ((tensorBy L.obj).obj M) i (c i)).arrow =
        (⨅ i, filtration M i (c i)).arrow ▷ L.obj :=
  iInfStepTensorIso_hom_arrow (I := RayIndex n) (G := Unit) L.obj
    (fun i ↦ .inl (i, c i)) (fun _ ↦ ()) M

@[reassoc (attr := simp)] theorem tensorLineIntersectionIso_inv_arrow :
    (tensorLineIntersectionIso L M c).inv ≫ (⨅ i, filtration M i (c i)).arrow ▷ L.obj =
      (⨅ i, filtration ((tensorBy L.obj).obj M) i (c i)).arrow :=
  iInfStepTensorIso_inv_arrow (I := RayIndex n) (G := Unit) L.obj
    (fun i ↦ .inl (i, c i)) (fun _ ↦ ()) M

end RayDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
