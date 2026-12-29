/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap

/-! # Restriction of scalars commutes with tensoring on the right -/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

namespace CategoryTheory.Mod

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A B : C} [MonObj A] [MonObj B] (f : B ⟶ A) [IsMonHom f] (L : C)

/-- Restricting the scalar action and tensoring leave the same action on the
underlying tensor product. -/
def comapTensorIso (M : Mod C A) :
    ((Mod.comap f).obj M).tensorLeft.obj L ≅ (Mod.comap f).obj (M.tensorLeft.obj L) := by
  refine Mod.isoOfSmulEq (((Mod.comap f).obj M).tensorLeft.obj L).mod
    ((Mod.comap f).obj (M.tensorLeft.obj L)).mod ?_
  erw [Mod.tensorLeft_smul, Mod.comap_obj_smul, Mod.comap_obj_smul, Mod.tensorLeft_smul]
  change (α_ B M.X L).inv ≫ (f ▷ M.X ≫ M.mod.smul) ▷ L =
    f ▷ (M.X ⊗ L) ≫ (α_ A M.X L).inv ≫ M.mod.smul ▷ L
  rw [comp_whiskerRight, associator_inv_naturality_left_assoc]

@[simp] theorem comapTensorIso_hom_hom (M : Mod C A) :
    (comapTensorIso f L M).hom.hom = 𝟙 (M.X ⊗ L) :=
  Mod.isoOfSmulEq_hom_hom _ _ _

@[simp] theorem comapTensorIso_inv_hom (M : Mod C A) :
    (comapTensorIso f L M).inv.hom = 𝟙 (M.X ⊗ L) :=
  Mod.isoOfSmulEq_inv_hom _ _ _

end CategoryTheory.Mod
