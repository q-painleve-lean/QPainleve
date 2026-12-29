/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Map

/-! # Transporting module twists along monoidal functors -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A : C} [MonObj A]

/-- The tensorator intertwines the action of the transported algebra. -/
def mapModTensorIso (M : Mod C A) (L : C) :
    ((F.mapMod A).obj M).tensorLeft.obj (F.obj L) ≅
      (F.mapMod A).obj (M.tensorLeft.obj L) := by
  refine Mod.mkIso (Functor.Monoidal.μIso F M.X L) ?_
  erw [Mod.tensorLeft_smul, mapMod_obj_smul, mapMod_obj_smul, Mod.tensorLeft_smul,
    Functor.Monoidal.μIso_hom]
  change ((α_ _ _ _).inv ≫ (μ F A M.X ≫ F.map _) ▷ _) ≫ μ F _ L =
    F.obj A ◁ μ F M.X L ≫ μ F A _ ≫ F.map _
  rw [comp_whiskerRight, Category.assoc, Category.assoc, μ_natural_left,
    F.map_comp, associativity_inv_assoc]

@[simp] theorem mapModTensorIso_hom_hom (M : Mod C A) (L : C) :
    (F.mapModTensorIso M L).hom.hom = μ F M.X L := by
  erw [mapModTensorIso, Mod.mkIso_hom_hom]
  rfl

@[simp] theorem mapModTensorIso_inv_hom (M : Mod C A) (L : C) :
    (F.mapModTensorIso M L).inv.hom = Functor.OplaxMonoidal.δ F M.X L := by
  erw [mapModTensorIso, Mod.mkIso_inv_hom]
  rfl

end CategoryTheory.Functor
