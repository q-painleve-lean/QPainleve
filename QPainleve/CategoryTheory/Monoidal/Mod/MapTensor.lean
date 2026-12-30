/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic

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

variable {L : C} (e : F.obj L ≅ 𝟙_ D)

/-- A trivialization after applying the functor induces a linear
isomorphism for the transported algebra. -/
def mapModUntwist (M : Mod C A) :
    (F.mapMod A).obj (M.tensorLeft.obj L) ≅ (F.mapMod A).obj M :=
  (F.mapModTensorIso M L).symm ≪≫ ((F.mapMod A).obj M).tensorLeft.mapIso e ≪≫
    ((F.mapMod A).obj M).tensorLeftUnitIso

@[simp] theorem mapModUntwist_hom_hom (M : Mod C A) :
    (F.mapModUntwist e M).hom.hom =
      OplaxMonoidal.δ F M.X L ≫ F.obj M.X ◁ e.hom ≫ (ρ_ (F.obj M.X)).hom := by
  simp only [mapModUntwist, Iso.trans_hom, Iso.symm_hom, Mod.comp_hom', mapModTensorIso_inv_hom,
    Mod.tensorLeftUnitIso_hom_hom]
  rfl

@[simp] theorem mapModUntwist_inv_hom (M : Mod C A) :
    (F.mapModUntwist e M).inv.hom =
      (ρ_ (F.obj M.X)).inv ≫ F.obj M.X ◁ e.inv ≫ μ F M.X L := by
  simp only [mapModUntwist, Iso.trans_inv, Iso.symm_inv, Mod.comp_hom', mapModTensorIso_hom_hom,
    Mod.tensorLeftUnitIso_inv_hom, Category.assoc]
  rfl

open Limits

variable [HasImages C] [HasImages D] [F.PreservesImageSubobjects]

/-- All image steps agree under the induced isomorphism. -/
theorem mapModUntwist_step (M : Mod C A) (U : Subobject M.X) :
    Subobject.mapIsoToOrderIso (id (α := F.obj (M.X ⊗ L) ≅ F.obj M.X)
      ((Mod.forget (F.obj A)).mapIso (F.mapModUntwist e M)))
      (imageSubobject (F.map (imageSubobject ((tensorRight L).map U.arrow)).arrow)) =
        imageSubobject (F.map U.arrow) := by
  let d := (Monoidal.commTensorRight F L).symm ≪≫
    isoWhiskerLeft F ((tensoringRight D).mapIso e) ≪≫ isoWhiskerLeft F (rightUnitorNatIso D)
  have h : (Mod.forget (F.obj A)).mapIso (F.mapModUntwist e M) = d.app M.X :=
    Iso.ext (mapModUntwist_hom_hom F e M)
  dsimp only [_root_.id]
  rw [h]
  exact imageSubobject_map_comp_of_iso_of_map_image d U.arrow
    (PreservesImageSubobjects.map_image_arrow _)

end CategoryTheory.Functor
