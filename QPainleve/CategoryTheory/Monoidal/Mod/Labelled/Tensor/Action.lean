/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Associator
public import TauCeti.CategoryTheory.Monoidal.Core

/-! # The right action on labelled module groupoids -/

public noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [HasImages C]
    {I G : Type*} {A : C} [MonObj A]

local notation "F" => Mod.Labelled I G A
local notation "R" => MonoidalCategory.tensorRight

variable [∀ L : C, (R L).PreservesImageSubobjects]

attribute [local instance] Mod.tensorRightAction

/-- The tensor action of the core of the ambient category on labelled
modules. Its coherence maps lift those of the module action and preserve
all steps. -/
abbrev tensorAction : MonoidalRightAction (Core C) F where
  actionObj M L := (tensorBy L.of).obj M
  actionHomLeft a L := (tensorBy L.of).map a
  actionHomRight M _ _ e := (tensorByIso e.iso).hom.app M
  actionAssocIso M L K := (tensorByAssocIso L.of K.of).app M
  actionUnitIso M := tensorByUnitIso.app M
  actionHomRight_id L M := by
    apply hom_ext
    rw [tensorByIso_hom_app_iso]
    exact Iso.ext (M.W.tensorLeft.map_id L.of)
  id_actionHomLeft L M := (tensorBy L.of).map_id M
  actionHom_comp a b e d := by
    apply hom_ext
    apply Iso.ext
    simp only [comp_iso, Iso.trans_hom, tensorBy_map_iso, tensorByIso_hom_app_iso,
      coreCategory_comp_iso]
    exact MonoidalRightAction.actionHom_comp a.iso.hom b.iso.hom e.iso.hom d.iso.hom
  actionAssocIso_hom_naturality a e d := by
    apply hom_ext
    apply Iso.ext
    simp only [comp_iso, tensorBy_map_iso, tensorByIso_hom_app_iso,
      Iso.app_hom, tensorByAssocIso_hom_app_iso]
    exact Mod.tensorLeftAssocIso_naturality a.iso.hom e.iso.hom d.iso.hom
  actionUnitIso_hom_naturality a := by
    apply hom_ext
    simp only [comp_iso, Iso.app_hom, tensorByUnitIso_hom_app_iso, tensorBy_map_iso]
    exact Iso.ext (Mod.tensorLeftUnitIso_naturality a.iso.hom)
  actionHomRight_whiskerRight e L M := by
    apply hom_ext
    simp only [comp_iso, Iso.app_hom, Iso.app_inv, tensorByIso_hom_app_iso, tensorBy_map_iso,
      tensorByAssocIso_hom_app_iso, tensorByAssocIso_inv_app_iso]
    exact Iso.ext (MonoidalRightAction.actionHomRight_whiskerRight e.iso.hom L.of M.W)
  whiskerRight_actionHomLeft L _ _ e M := by
    apply hom_ext
    simp only [comp_iso, Iso.app_hom, Iso.app_inv, tensorByIso_hom_app_iso,
      tensorByAssocIso_hom_app_iso, tensorByAssocIso_inv_app_iso]
    exact Iso.ext (MonoidalRightAction.whiskerRight_actionHomLeft L.of e.iso.hom M.W)
  actionHom_associator L K T M := by
    apply hom_ext
    simp only [comp_iso, Iso.app_hom, tensorByIso_hom_app_iso, tensorBy_map_iso,
      tensorByAssocIso_hom_app_iso]
    exact Iso.ext (MonoidalRightAction.actionHom_associator L.of K.of T.of M.W)
  actionHom_leftUnitor L M := by
    apply hom_ext
    simp only [comp_iso, Iso.app_hom, tensorByIso_hom_app_iso, tensorBy_map_iso,
      tensorByAssocIso_hom_app_iso, tensorByUnitIso_hom_app_iso]
    exact Iso.ext (Mod.tensorLeft_leftUnitor M.W L.of)
  actionHom_rightUnitor L M := by
    apply hom_ext
    simp only [comp_iso, Iso.app_hom, tensorByIso_hom_app_iso,
      tensorByAssocIso_hom_app_iso, tensorByUnitIso_hom_app_iso]
    exact Iso.ext (Mod.tensorLeft_rightUnitor M.W L.of)

/-- The action tensors the underlying module on the right. -/
@[simp] theorem tensorAction_actionObj_W (M : F) (L : Core C) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionObj M L).W =
      (Mod.tensorRight L.of).obj M.W :=
  rfl

/-- Each step is the image of its tensored inclusion. -/
@[simp] theorem tensorAction_actionObj_step (M : F) (L : Core C) (i : I) (k : G) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionObj M L).step i k =
      imageSubobject ((R L.of).map (M.step i k).arrow) :=
  rfl

/-- The action tensors a labelled isomorphism on the right. -/
@[simp] theorem tensorAction_actionHomLeft_iso {M N : F} (a : M ⟶ N) (L : Core C) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionHomLeft a L).iso =
      (Mod.tensorRight L.of).mapIso a.iso :=
  rfl

/-- A change of tensor factor acts through the underlying module. -/
@[simp] theorem tensorAction_actionHomRight_iso (M : F) {L K : Core C} (e : L ⟶ K) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionHomRight M e).iso =
      M.W.tensorLeft.mapIso e.iso :=
  tensorByIso_hom_app_iso e.iso M

/-- The associator acts by the corresponding module isomorphism. -/
@[simp] theorem tensorAction_actionAssocIso_hom_iso (M : F) (L K : Core C) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionAssocIso M L K).hom.iso =
      M.W.tensorLeftAssocIso L.of K.of :=
  tensorByAssocIso_hom_app_iso L.of K.of M

/-- The inverse associator acts by the corresponding module isomorphism. -/
@[simp] theorem tensorAction_actionAssocIso_inv_iso (M : F) (L K : Core C) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionAssocIso M L K).inv.iso =
      (M.W.tensorLeftAssocIso L.of K.of).symm :=
  tensorByAssocIso_inv_app_iso L.of K.of M

/-- The unitor acts by the corresponding module isomorphism. -/
@[simp] theorem tensorAction_actionUnitIso_hom_iso (M : F) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionUnitIso (C := Core C) M).hom.iso =
      M.W.tensorLeftUnitIso :=
  tensorByUnitIso_hom_app_iso M

/-- The inverse unitor acts by the corresponding module isomorphism. -/
@[simp] theorem tensorAction_actionUnitIso_inv_iso (M : F) :
    letI := tensorAction (I := I) (G := G) (A := A)
    (MonoidalRightAction.actionUnitIso (C := Core C) M).inv.iso =
      M.W.tensorLeftUnitIso.symm :=
  tensorByUnitIso_inv_app_iso M

end CategoryTheory.Mod.Labelled
