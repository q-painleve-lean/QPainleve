/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import TauCeti.CategoryTheory.Functor.LiftFaithful
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Select
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Functor

/-! # The line functor of a labelled window -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.ObjectProperty

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A))

local notation "𝓛" => Core (InvertibleSheaf Y)

variable {J B : Type*} (σ : J → B → I × G) (t : J → B)

local notation "U" => P.ι ⋙ Mod.Labelled.select σ
local notation "W₀" => (U) ⋙ windowFunctor t
local notation "Inv" => TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y

variable (hw : ∀ M : P.FullSubcategory, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
    ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj)))

/-- The selected intersection viewed as a line, with isomorphisms induced
by those of the whole labelled module. -/
def windowLine : P.FullSubcategory ⥤ 𝓛 :=
  Core.functorToCore ((Inv).lift (W₀) hw)

local notation "F" => windowLine P σ t hw

@[simp] theorem windowLine_obj (M : P.FullSubcategory) :
    ((F).obj M).of.obj = (windowFunctor t).obj ((U).obj M) := by rfl

@[simp] theorem windowLine_map {M N : P.FullSubcategory} (a : M ⟶ N) :
    ((F).map a).iso.hom.hom =
      eqToHom (windowLine_obj P σ t hw M) ≫ (windowFunctor t).map ((U).map a) ≫
        eqToHom (windowLine_obj P σ t hw N).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- A line-valued functor agreeing with the selected intersection as a module-valued
functor is the window line functor. -/
theorem eq_windowLine (K : P.FullSubcategory ⥤ Core (InvertibleSheaf Y))
    (hw : ∀ M : P.FullSubcategory, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
      ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj)))
    (he : K ⋙ Core.inclusion _ ⋙ (Inv).ι = P.ι ⋙ Mod.Labelled.select σ ⋙ windowFunctor t) :
    K = P.windowLine σ t hw := by
  let H := Core.inclusion _ ⋙ (Inv).ι
  exact CategoryTheory.Functor.eq_of_comp_eq_comp_of_faithful (W := H)
    (fun _ _ h ↦ congrArg Core.mk (ObjectProperty.FullSubcategory.ext h)) he

end CategoryTheory.ObjectProperty
