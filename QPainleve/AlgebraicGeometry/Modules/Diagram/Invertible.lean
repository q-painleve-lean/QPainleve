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

/-- The identity comparison on lines transports along the diagram's identity law
before applying the pullback unit. -/
@[simp] theorem linesOn_mapId_hom_app (i : LocallyDiscrete Jᵒᵖ)
    (M : InvertibleSheaf (X.obj i.as.unop)) :
    ((linesOn X).mapId i).hom.app M =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj M) (X.map_id i.as.unop)) ≫
        (InvertibleSheaf.pullbackId _).hom.app M := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((overDiagram X).mapId i).hom.toNatTrans.app M.obj = _
  erw [overDiagram_mapId_hom_app, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.eqToHom_hom, InvertibleSheaf.pullbackId_hom_app_hom]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rfl

/-- The composition comparison on lines transports along the diagram's composition law
before applying the inverse pullback comparison. -/
@[simp] theorem linesOn_mapComp_hom_app {i j k : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j) (b : j ⟶ k)
    (M : InvertibleSheaf (X.obj i.as.unop)) :
    ((linesOn X).mapComp a b).hom.app M =
      (InvertibleSheaf.pullbackCompIsoOfEq (X.map_comp b.as.unop a.as.unop).symm).inv.app M := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((overDiagram X).mapComp a b).hom.toNatTrans.app M.obj = _
  erw [overDiagram_mapComp_hom_app, InvertibleSheaf.pullbackCompIsoOfEq_inv_app,
    ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom]
  simp only [pullbackCongr, eqToIso.inv, eqToHom_app]
  rfl

end AlgebraicGeometry.Scheme.Modules
