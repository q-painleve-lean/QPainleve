/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.PointsWithLine
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible.Stack
import TauCeti.CategoryTheory.Sites.Descent.SigmaOver

/-! # Descent for relative points equipped with a line -/

public section

open CategoryTheory Pseudofunctor

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Relative points equipped with a line satisfy fpqc descent. First the
points glue by subcanonicity, then the lines glue over the resulting point.
This works for arbitrary morphisms, including nonseparated ones. -/
instance pointsWithLine_isStack :
    (pointsWithLine f).IsStack (Scheme.fpqcTopology.over S) := by
  let Y := Over.forget (Over.mk f) ⋙ Over.forget S
  have := linesOn_fullsubcategory_core_isStack_of_iteratedSlice Y (Iso.refl _) le_rfl
  exact isStack_sigmaOver.{u, u + 1, u, u + 1} _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

end AlgebraicGeometry.Scheme.Modules
