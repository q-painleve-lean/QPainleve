/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Limits.CategoricalPullback.CostructuredArrow
public import QPainleve.AlgebraicGeometry.Modules.Diagram.UnitLine
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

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
abbrev lineFrames := twoFiberProduct.{u+1, u} L (unitLine X)

namespace lineFrames

local notation "E" => lineFrames L
local notation "𝓛" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X))
local notation "U" i:arg => CategoryTheory.Functor.obj
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app (unitLine X) i)) default

/-- Forget the trivialization. -/
abbrev forget : E ⟶ F := twoFiberProduct.fst L (unitLine X)

/-- In each fibre a frame is an object together with an arrow to the unit line. -/
@[expose] def fiberEquivalence (i : LocallyDiscrete Jᵒᵖ) :
    (E).obj i ≌ CostructuredArrow (L.app i).toFunctor (U i) :=
  CategoryTheory.Limits.CategoricalPullback.equivCostructuredArrow (L.app i).toFunctor (U i)
    ((terminal (C := J)).obj i)

local notation "e" => fiberEquivalence L

@[simp] theorem fiberEquivalence_functor_obj_left (i : LocallyDiscrete Jᵒᵖ) (M : (E).obj i) :
    ((e i).functor.obj M).left = M.fst := by rfl

@[simp] theorem fiberEquivalence_functor_obj_hom (i : LocallyDiscrete Jᵒᵖ) (M : (E).obj i) :
    ((e i).functor.obj M).hom = M.iso.hom := by rfl

@[simp] theorem fiberEquivalence_functor_map_left (i : LocallyDiscrete Jᵒᵖ)
    {M N : (E).obj i} (f : M ⟶ N) :
    ((e i).functor.map f).left = f.fst := by rfl

/-- Under the equivalence the projection is the usual forgetful functor. -/
theorem fiberEquivalence_comp_proj (i : LocallyDiscrete Jᵒᵖ) :
    (e i).functor ⋙ CostructuredArrow.proj _ _ = ((forget L).app i).toFunctor := by rfl

/-- The transported frame first compares the line with the pulled-back line,
then pulls back the frame and uses the monoidal unit comparison. -/
theorem fiberEquivalence_map_obj_hom {i j : LocallyDiscrete Jᵒᵖ}
    (a : i ⟶ j) (M : (E).obj i) :
    ((e j).functor.obj (((E).map a).toFunctor.obj M)).hom =
      (L.naturality a).hom.toNatTrans.app M.fst ≫
        ((𝓛).map a).toFunctor.map M.iso.hom ≫
          (Core.isoMk (Functor.Monoidal.εIso
            (InvertibleSheaf.pullback (X.map a.as.unop)))).inv := by
  rw [fiberEquivalence_functor_obj_hom, twoFiberProduct.map_obj_iso']
  exact twoFiberProduct.mapIso_hom.{u+1, u} L (unitLine X) a.as M

end lineFrames

end AlgebraicGeometry.Scheme.Modules
