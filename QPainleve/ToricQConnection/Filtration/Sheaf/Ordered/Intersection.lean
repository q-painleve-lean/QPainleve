/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Tensor
import QPainleve.CategoryTheory.Subobject.InfEquivalence

/-! # The common intersection of the integer steps under line twists -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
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
  rw [filtration_tensorBy]
  simp only [Limits.imageSubobject_mono]
  exact ((R).mk_map_iInf_arrow_of_equivalence (fun i ↦ filtration M i (c i))).symm

/-- Tensoring by a line commutes with the common intersection, without
a surjectivity or rank hypothesis on the diagonal. -/
def tensorLineIntersectionIso :
    (R).obj (⨅ i, filtration M i (c i) : Subobject M.W.X) ≅
      (⨅ i, filtration ((tensorBy L.obj).obj M) i (c i) :
        Subobject ((tensorBy L.obj).obj M).W.X) :=
  Subobject.isoOfMkEq ((R).map (⨅ i, filtration M i (c i)).arrow) _
    (tensorBy_intersection L M c).symm

@[reassoc (attr := simp)] theorem tensorLineIntersectionIso_hom_arrow :
    (tensorLineIntersectionIso L M c).hom ≫
      (⨅ i, filtration ((tensorBy L.obj).obj M) i (c i)).arrow =
        (⨅ i, filtration M i (c i)).arrow ▷ L.obj := by
  exact Subobject.ofMkLE_arrow (tensorBy_intersection L M c).ge

end RayDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
