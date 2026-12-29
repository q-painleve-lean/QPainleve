/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Core

/-! # Lifting strong transformations from groupoid fibres to the fibrewise core -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] [IsLocallyGroupoid B] {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G)

variable [∀ i, IsGroupoid (F.obj i)]

attribute [local instance] Groupoid.ofIsGroupoid

-- The naturality formulas compare isomorphisms with definitionally equal endpoints.
/-- A strong transformation from a pseudofunctor with groupoid fibres factors through
the fibrewise core of its target. -/
@[expose] def toCore : F ⟶ G.core where
  app i := (Core.functorToCore (η.app i).toFunctor).toCatHom
  naturality a := Cat.Hom.isoMk (NatIso.ofComponents
    (fun M ↦ Core.isoMk ((Cat.Hom.toNatIso (η.naturality a)).app M))
    (fun f ↦ Core.hom_ext ((η.naturality a).hom.toNatTrans.naturality f)))
  naturality_naturality {i j a b} α := by
    ext M
    apply Core.hom_ext
    have H := congrArg (fun t ↦ Cat.Hom₂.toNatTrans t |>.app M) (η.naturality_naturality α)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at H
    exact H
  naturality_id i := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
      _ _ _ (fun M ↦ ?_)
    · apply Core.hom_ext
      change (η.naturality (𝟙 i)).hom.toNatTrans.app M ≫
        ((G.core.mapId i).hom.toNatTrans.app _).iso.hom =
        (η.app i).toFunctor.map ((F.mapId i).hom.toNatTrans.app M)
      rw [core_mapId_hom_app_iso_hom,
        naturality_id_hom_app, Category.assoc]
      erw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.comp_id]
  naturality_comp {i j k} a b := by
    refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ (fun M ↦ ?_)
    · apply Core.hom_ext
      change (η.naturality (a ≫ b)).hom.toNatTrans.app M ≫
        ((G.core.mapComp a b).hom.toNatTrans.app _).iso.hom =
          (η.app k).toFunctor.map ((F.mapComp a b).hom.toNatTrans.app M) ≫
          (η.naturality b).hom.toNatTrans.app ((F.map a).toFunctor.obj M) ≫
            (G.map b).toFunctor.map ((η.naturality a).hom.toNatTrans.app M)
      rw [core_mapComp_hom_app_iso_hom,
        naturality_comp_hom_app, Category.assoc, Category.assoc, Category.assoc]
      erw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.comp_id]

/-- The component functor is the canonical factorization through the core. -/
@[simp] theorem toCore_app_toFunctor (i : B) :
    (η.toCore.app i).toFunctor = Core.functorToCore (η.app i).toFunctor := by rfl

/-- The naturality component retains the original isomorphism. -/
@[simp] theorem toCore_naturality_hom_app_iso {i j : B} (a : i ⟶ j) (M : F.obj i) :
    ((η.toCore.naturality a).hom.toNatTrans.app M).iso =
      (Cat.Hom.toNatIso (η.naturality a)).app M := by rfl

/-- The inverse naturality component retains the inverse isomorphism. -/
@[simp] theorem toCore_naturality_inv_app_iso {i j : B} (a : i ⟶ j) (M : F.obj i) :
    ((η.toCore.naturality a).inv.toNatTrans.app M).iso =
      ((Cat.Hom.toNatIso (η.naturality a)).app M).symm := by rfl

end CategoryTheory.Pseudofunctor.StrongTrans
