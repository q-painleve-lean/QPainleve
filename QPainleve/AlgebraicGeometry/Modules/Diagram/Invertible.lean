/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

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

section

variable {Y S : Scheme.{u}} {f : Y ⟶ S}

local notation "D" => Over.forget (Over.mk f) ⋙ Over.forget S
local notation "J₀" => LocallyDiscrete (Over (Over.mk f))ᵒᵖ

/-- The identity comparison on lines over a relative point is the pullback unit. -/
@[simp] theorem linesOn_over_mapId_hom_app (i : J₀) (M : InvertibleSheaf i.as.unop.left.left) :
    ((linesOn D).mapId i).hom.app M = (InvertibleSheaf.pullbackId _).hom.app M := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((overDiagram D).mapId i).hom.toNatTrans.app M.obj = _
  erw [overDiagram_mapId_hom_app, InvertibleSheaf.pullbackId_hom_app_hom]
  rfl

/-- The composition comparison on the slice is inverse to iterated pullback. -/
@[simp] theorem linesOn_over_mapComp_hom_app {i j k : J₀} (a : i ⟶ j) (b : j ⟶ k)
    (M : InvertibleSheaf i.as.unop.left.left) :
    ((linesOn D).mapComp a b).hom.app M =
      (InvertibleSheaf.pullbackComp b.as.unop.left.left a.as.unop.left.left).inv.app M := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((overDiagram D).mapComp a b).hom.toNatTrans.app M.obj = _
  erw [overDiagram_mapComp_hom_app, InvertibleSheaf.pullbackComp_inv_app_hom]
  exact Category.id_comp _

end

end AlgebraicGeometry.Scheme.Modules
