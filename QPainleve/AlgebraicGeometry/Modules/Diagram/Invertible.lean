/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

/-! # Lines on a diagram of schemes -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J : Type*} [Category* J] (X : J ⥤ Scheme.{u})

/-- The pullback-stable property cutting out the invertible modules on
each scheme of the diagram. Its fibres are the usual categories of lines. -/
@[expose] def linesOn : (overDiagram X).ObjectProperty where
  prop i := isInvertible (X.obj i.as.unop)

@[simp] theorem linesOn_prop (i : LocallyDiscrete Jᵒᵖ) :
    (linesOn X).prop i = isInvertible (X.obj i.as.unop) := by rfl

instance linesOn_closedUnderMapObj : (linesOn X).IsClosedUnderMapObj where
  map_obj {_ _ M} h a :=
    SheafOfModules.isInvertible_pullback (X.map a.as.unop) M (hM := h)

instance linesOn_closedUnderIsomorphisms : (linesOn X).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms i :=
    inferInstanceAs (isInvertible (X.obj i.as.unop)).IsClosedUnderIsomorphisms

end AlgebraicGeometry.Scheme.Modules
