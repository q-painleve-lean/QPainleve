/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Action

/-! # Tensoring labelled modules with an object

The algebra is fixed. It acts through the first factor, and each
labelled step is transported by taking the image of the tensored arrow.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [HasImages C]
    {I G : Type*} {A : C} [MonObj A]

local notation "F" => Mod.Labelled I G A
local notation "R" => MonoidalCategory.tensorRight

/-- Tensor on the right, with the original algebra acting on the left. -/
@[expose, simps! obj_W obj_step map_iso]
def tensorBy (L : C) : F ⥤ F where
  obj M := ⟨(Mod.tensorRight L).obj M.W,
    fun i k ↦ imageSubobject ((R L).map (M.step i k).arrow)⟩
  map a := ⟨(Mod.tensorRight L).mapIso a.iso, fun i k ↦
    ((R L).imageSubobject_map_mapIsoToOrderIso ((Mod.forget A).mapIso a.iso) _).symm.trans
      (congrArg (fun U : Subobject _ ↦ imageSubobject ((R L).map U.arrow)) (a.map_step i k))⟩
  map_id M := hom_ext (Iso.ext ((Mod.tensorRight L).map_id M.W))
  map_comp a b := hom_ext (Iso.ext ((Mod.tensorRight L).map_comp a.iso.hom b.iso.hom))

/-- The isomorphism of labelled modules coming from a change of tensor factor. -/
def tensorByIso {L K : C} (e : L ≅ K) : tensorBy (I := I) (G := G) (A := A) L ≅ tensorBy K := by
  refine NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨M.W.tensorLeft.mapIso e, fun i k ↦ ?_⟩) ?_
  · exact Subobject.map_imageSubobject_of_natIso ((tensoringRight C).mapIso e)
      (M.step i k).arrow
  · intro M N a
    apply hom_ext
    apply Iso.ext
    apply Mod.hom_ext
    exact (whisker_exchange a.iso.hom.hom e.hom).symm

@[simp] theorem tensorByIso_hom_app_iso {L K : C} (e : L ≅ K) (M : F) :
    ((tensorByIso e).hom.app M).iso = M.W.tensorLeft.mapIso e := by rfl

@[simp] theorem tensorByIso_inv_app_iso {L K : C} (e : L ≅ K) (M : F) :
    ((tensorByIso e).inv.app M).iso = M.W.tensorLeft.mapIso e.symm := by rfl

end CategoryTheory.Mod.Labelled
