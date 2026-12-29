/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Basic

/-! # The unitor and associator for labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [HasImages C]
    {I G : Type*} {A : C} [MonObj A]

local notation "Lab" => Mod.Labelled I G A
local notation "R" => MonoidalCategory.tensorRight

/-- Tensoring by the unit object returns the original steps. -/
def tensorByUnitIso : tensorBy (I := I) (G := G) (A := A) (𝟙_ C) ≅ 𝟭 Lab := by
  refine NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨M.W.tensorLeftUnitIso, fun i k ↦ ?_⟩) ?_
  · have he : (Mod.forget A).mapIso M.W.tensorLeftUnitIso =
        (rightUnitorNatIso C).app M.W.X := Iso.ext (Mod.tensorLeftUnitIso_hom_hom M.W)
    erw [he]
    exact Subobject.map_imageSubobject_of_isoId (rightUnitorNatIso C) (M.step i k)
  · intro M N a
    exact hom_ext (Iso.ext (Mod.tensorLeftUnitIso_naturality a.iso.hom).symm)

@[simp] theorem tensorByUnitIso_hom_app_iso (M : Lab) :
    (tensorByUnitIso.hom.app M).iso = M.W.tensorLeftUnitIso := by rfl

@[simp] theorem tensorByUnitIso_inv_app_iso (M : Lab) :
    (tensorByUnitIso.inv.app M).iso = M.W.tensorLeftUnitIso.symm := by rfl

variable (L K : C) [(R K).PreservesImageSubobjects]

/-- Iterated images give the same steps as tensoring by the product.
Only the second tensor functor needs to preserve images. -/
def tensorByAssocIso :
    tensorBy (I := I) (G := G) (A := A) (L ⊗ K) ≅ tensorBy L ⋙ tensorBy K := by
  refine NatIso.ofComponents (fun M ↦ (Groupoid.isoEquivHom _ _).symm
    ⟨M.W.tensorLeftAssocIso L K, fun i k ↦ ?_⟩) ?_
  · have he : (Mod.forget A).mapIso (M.W.tensorLeftAssocIso L K) =
        (tensorRightTensor L K).app M.W.X := Iso.ext (Mod.tensorLeftAssocIso_hom_hom M.W L K)
    erw [he, ← OrderIso.eq_symm_apply]
    refine (Subobject.map_imageSubobject_of_natIso (tensorRightTensor L K).symm
      (M.step i k).arrow).symm.trans ?_
    exact congrArg (Subobject.mapIsoToOrderIso ((tensorRightTensor L K).symm.app M.W.X))
      (Functor.PreservesImageSubobjects.map_image_arrow (F := R K)
        ((R L).map (M.step i k).arrow)).symm
  · intro M N a
    apply hom_ext
    apply Iso.ext
    apply Mod.hom_ext
    change a.iso.hom.hom ▷ (L ⊗ K) ≫ (N.W.tensorLeftAssocIso L K).hom.hom =
      (M.W.tensorLeftAssocIso L K).hom.hom ≫ (a.iso.hom.hom ▷ L) ▷ K
    rw [Mod.tensorLeftAssocIso_hom_hom, Mod.tensorLeftAssocIso_hom_hom]
    simp

@[simp] theorem tensorByAssocIso_hom_app_iso (M : Lab) :
    ((tensorByAssocIso L K).hom.app M).iso = M.W.tensorLeftAssocIso L K := by rfl

@[simp] theorem tensorByAssocIso_inv_app_iso (M : Lab) :
    ((tensorByAssocIso L K).inv.app M).iso = (M.W.tensorLeftAssocIso L K).symm := by rfl

end CategoryTheory.Mod.Labelled
