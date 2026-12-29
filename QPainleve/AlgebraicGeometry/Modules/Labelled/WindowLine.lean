/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.WindowFrame

/-! # Recognizing the line functor of a labelled window -/

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.ObjectProperty

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A))
    {J B : Type*} (σ : J → B → I × G) (t : J → B)

local notation "Inv" => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y

/-- A line-valued functor agreeing with the selected intersection as a module-valued
functor is the window line functor. -/
theorem eq_windowLine (F : P.FullSubcategory ⥤ Core (InvertibleSheaf Y))
    (hw : ∀ M : P.FullSubcategory, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
      ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj)))
    (he : F ⋙ Core.inclusion _ ⋙ (Inv).ι = P.ι ⋙ Mod.Labelled.select σ ⋙ windowFunctor t) :
    F = P.windowLine σ t hw := by
  let H := Core.inclusion _ ⋙ (Inv).ι
  refine CategoryTheory.Functor.ext (fun M ↦ congrArg Core.mk
    (ObjectProperty.FullSubcategory.ext ((CategoryTheory.Functor.congr_obj he M).trans
      (P.windowLine_obj σ t hw M).symm))) ?_
  intro M N f
  apply H.map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [H, Functor.comp_map, ObjectProperty.ι_map, Core.inclusion_map,
    ObjectProperty.windowLine_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact CategoryTheory.Functor.congr_hom he f

end CategoryTheory.ObjectProperty
