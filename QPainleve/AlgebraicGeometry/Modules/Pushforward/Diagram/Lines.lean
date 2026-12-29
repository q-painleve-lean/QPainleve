/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Diagram.Basic
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # Direct image of lines along an equifibered transformation -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J : Type*} [Category* J] {X Y : J ⥤ Scheme.{u}} (p : X ⟶ Y)
    (hp : NatTrans.Equifibered p) [∀ i, IsAffineHom (p.app i)]

/-- Direct image on the groupoid of lines commutes with the transitions of
a cartesian diagram of affine morphisms. -/
@[expose] def diagramPushforwardLines :
    (linesOn X).fullsubcategory.core ⟶ (overDiagram Y).core :=
  (diagramPushforward p (linesOn X) (fun {i _} a M ↦ by
    let L : (X.obj i.as.unop).Modules := M.obj
    have : L.IsQuasicoherent :=
      InvertibleSheaf.isInvertible_le_isQuasicoherent (X.obj i.as.unop) _ M.property
    exact isIso_pushforwardBaseChange_app_of_isAffineHom (hp a.as.unop) L)).core

@[simp] theorem diagramPushforwardLines_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((diagramPushforwardLines p hp).app i).toFunctor =
      ((SheafOfModules.isInvertible (X.obj i.as.unop)).ι ⋙
        pushforward (p.app i.as.unop)).core := by rfl

variable {i j : LocallyDiscrete Jᵒᵖ}

@[simp] theorem diagramPushforwardLines_naturality_inv_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf (X.obj i.as.unop))) :
    (((diagramPushforwardLines p hp).naturality a).inv.toNatTrans.app M).iso.hom =
      (pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M.of.obj := by
  unfold diagramPushforwardLines
  erw [Pseudofunctor.StrongTrans.core_naturality_inv_app_iso, Iso.symm_hom, Iso.app_inv,
    Cat.Hom.toNatIso_inv, diagramPushforward_naturality_inv_app]

@[simp] theorem diagramPushforwardLines_naturality_hom_app_iso_hom (a : i ⟶ j)
    (M : Core (InvertibleSheaf (X.obj i.as.unop))) :
    (((diagramPushforwardLines p hp).naturality a).hom.toNatTrans.app M).iso.hom =
      letI : M.of.obj.IsQuasicoherent :=
        InvertibleSheaf.isInvertible_le_isQuasicoherent _ _ M.of.property
      letI := isIso_pushforwardBaseChange_app_of_isAffineHom (hp a.as.unop) M.of.obj
      inv ((pushforwardBaseChange ⟨p.naturality a.as.unop⟩).app M.of.obj) := by
  unfold diagramPushforwardLines
  erw [Pseudofunctor.StrongTrans.core_naturality_hom_app_iso, Iso.app_hom,
    Cat.Hom.toNatIso_hom, diagramPushforward_naturality_hom_app]

end AlgebraicGeometry.Scheme.Modules
