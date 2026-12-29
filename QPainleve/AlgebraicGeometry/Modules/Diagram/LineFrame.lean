/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.Frames
public import QPainleve.AlgebraicGeometry.Modules.Diagram.UnitLine

/-!
# Trivializations of a line-valued transformation

Pulling back along the unit point adds a trivialization of the chosen line.
The resulting family has the ordinary costructured arrow categories as its
fibres, up to equivalence.
-/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Pseudofunctor.StrongTrans CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J : Type*} [Category* J] {X : J ⥤ Scheme.{u}}
    {F : LocallyDiscrete Jᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (L : F ⟶ (linesOn X).fullsubcategory.core)

/-- Objects of the family together with a trivialization of their line. -/
abbrev lineFrames := frames.{u+1,u} L (unitLine X)

namespace lineFrames

local notation "E" => lineFrames L
local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))

/-- At the unit point the structural map is the trivialization. -/
@[simp↓] theorem fiberEquivalence_functor_obj_hom (i : LocallyDiscrete Jᵒᵖ) (M : (E).obj i) :
    ((frames.fiberEquivalence.{u+1,u} L (unitLine X) i).functor.obj M).hom =
      eqToHom (congrArg (L.app i).toFunctor.obj
        (frames.fiberEquivalence_functor_obj_left.{u+1,u} L (unitLine X) i M)) ≫
          M.iso.hom ≫ eqToHom ((unitLine_app_obj X i M.snd).trans
            (unitLine_app_obj X i default).symm) := by
  rw [frames.fiberEquivalence_functor_obj_hom]
  rw [eqToHom_map]

/-- The transported frame first compares the line with the pulled-back line,
then pulls back the frame and uses the monoidal unit comparison. -/
@[simp↓ high] theorem fiberEquivalence_map_obj_hom {i j : LocallyDiscrete Jᵒᵖ}
    (a : i ⟶ j) (M : (E).obj i) :
    ((frames.fiberEquivalence.{u+1,u} L (unitLine X) j).functor.obj
      (((E).map a).toFunctor.obj M)).hom =
      eqToHom (congrArg (L.app j).toFunctor.obj (frames.fiberEquivalence_functor_obj_left.{u+1,u}
        L (unitLine X) j (((E).map a).toFunctor.obj M))) ≫
      ((L.naturality a).hom.toNatTrans.app M.fst ≫
        ((𝓛).map a).toFunctor.map M.iso.hom ≫
          eqToHom (congrArg ((𝓛).map a).toFunctor.obj (unitLine_app_obj X i M.snd)) ≫
          (Core.isoMk (Functor.Monoidal.εIso
            (InvertibleSheaf.pullback (X.map a.as.unop)))).inv ≫
          eqToHom (unitLine_app_obj X j
            ((TauCeti.Stack.terminal.map a).toFunctor.obj M.snd)).symm) ≫
        eqToHom ((unitLine_app_obj X j ((TauCeti.Stack.terminal.map a).toFunctor.obj M.snd)).trans
          (unitLine_app_obj X j default).symm) := by
  rw [fiberEquivalence_functor_obj_hom, twoFiberProduct.map_obj_iso']
  erw [twoFiberProduct.mapIso_hom, unitLine_naturality_inv_app]
  rfl

end lineFrames

end AlgebraicGeometry.Scheme.Modules
