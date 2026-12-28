/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Core

/-! # Restricting strong transformations to fibre groupoids -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe v u

/-- The hom categories in a locally discrete bicategory are discrete groupoids. -/
instance CategoryTheory.LocallyDiscrete.instIsLocallyGroupoid (B : Type*) [Category* B] :
    IsLocallyGroupoid (LocallyDiscrete B) :=
  fun i j ↦ inferInstanceAs (IsGroupoid (Discrete (i.as ⟶ j.as)))

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] [IsLocallyGroupoid B] {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G)

/-- Apply a strong transformation on the maximal subgroupoids of its fibres. -/
-- Expose the component functors, which occur in the types of naturality morphisms.
@[expose] def core : F.core ⟶ G.core where
  app i := (η.app i).toFunctor.core.toCatHom
  naturality a := Cat.Hom.isoMk (Cat.Hom.toNatIso (η.naturality a)).core
  naturality_naturality {i j a b} α := by
    ext M
    apply Core.hom_ext
    have H := congrArg (fun t ↦ Cat.Hom₂.toNatTrans t |>.app M.of) (η.naturality_naturality α)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at H
    exact H
  naturality_id i := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
      _ _ _ (fun M ↦ ?_)
    · apply Core.hom_ext
      change (η.naturality (𝟙 i)).hom.toNatTrans.app M.of ≫
        ((G.core.mapId i).hom.toNatTrans.app _).iso.hom =
        (η.app i).toFunctor.map ((F.core.mapId i).hom.toNatTrans.app M).iso.hom
      rw [core_mapId_hom_app_iso_hom, core_mapId_hom_app_iso_hom,
        naturality_id_hom_app, Category.assoc]
      erw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.comp_id]
  naturality_comp {i j k} a b := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ (fun M ↦ ?_)
    · apply Core.hom_ext
      change (η.naturality (a ≫ b)).hom.toNatTrans.app M.of ≫
        ((G.core.mapComp a b).hom.toNatTrans.app _).iso.hom =
          (η.app k).toFunctor.map ((F.core.mapComp a b).hom.toNatTrans.app M).iso.hom ≫
          (η.naturality b).hom.toNatTrans.app ((F.map a).toFunctor.obj M.of) ≫
            (G.map b).toFunctor.map ((η.naturality a).hom.toNatTrans.app M.of)
      rw [core_mapComp_hom_app_iso_hom, core_mapComp_hom_app_iso_hom,
        naturality_comp_hom_app, Category.assoc, Category.assoc, Category.assoc]
      erw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.comp_id]

@[simp] theorem core_app_toFunctor (i : B) :
    (η.core.app i).toFunctor = (η.app i).toFunctor.core := by rfl

@[simp] theorem core_naturality_hom_app_iso {i j : B} (a : i ⟶ j) (M : F.core.obj i) :
    ((η.core.naturality a).hom.toNatTrans.app M).iso =
      (Cat.Hom.toNatIso (η.naturality a)).app M.of := by rfl

@[simp] theorem core_naturality_inv_app_iso {i j : B} (a : i ⟶ j) (M : F.core.obj i) :
    ((η.core.naturality a).inv.toNatTrans.app M).iso =
      ((Cat.Hom.toNatIso (η.naturality a)).app M.of).symm := by rfl

end CategoryTheory.Pseudofunctor.StrongTrans
