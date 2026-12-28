/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# The pseudofunctor of labelled modules

The comparison isomorphisms are those of the modules, with all steps
retained. Forgetting the steps defines a strong transformation.
-/

public noncomputable section

open CategoryTheory Bicategory Limits
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj

universe u v

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B : Type*} [Category* B] {F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    (A : MonoidFamily F) [F.HasMonoidalComparisons]

variable [∀ X, HasImages (F.obj X)] [∀ X, Balanced (F.obj X)]
    [∀ X, HasEqualizers (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]
    (I G : Type*) {X Y Z : LocallyDiscrete B}

/-- Modules with an indexed family of subobjects and isomorphisms carrying
each subobject to the corresponding one, contravariant for diagrams on an opposite. -/
@[expose] def labelled :=
  LocallyDiscrete.mkCatPseudofunctor (B₀ := B)
    (obj := fun X ↦ Cat.of (Labelled I G (A.obj (.mk X)).X))
    (fun f ↦ A.labelledMap I G f.toLoc) (fun X ↦ A.labelledId I G (.mk X))
    (fun f g k w ↦ A.labelledComp I G f.toLoc g.toLoc k.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, w]))
    (fun f g h fg gh fgh hfg hgh hfgh M ↦ by
      apply (Labelled.forget (I := I) (G := G) (B := (A.obj (.mk _)).X)).map_injective
      erw [Labelled.forget_map, Labelled.forget_map, Labelled.comp_iso, Labelled.comp_iso,
        Iso.trans_hom, Iso.trans_hom, labelledMap_map_iso, Functor.mapIso_hom,
        labelledComp_hom_app_iso, labelledComp_hom_app_iso,
        labelledComp_hom_app_iso, labelledComp_hom_app_iso]
      have h := A.modules.compIso_hom_comp_map_compIso_hom f g h fg gh fgh hfg hgh hfgh M.W
      erw [modules_compIso_eq, modules_compIso_eq, modules_compIso_eq, modules_compIso_eq] at h
      exact h)
    (fun f M ↦ by
      apply (Labelled.forget (I := I) (G := G) (B := (A.obj (.mk _)).X)).map_injective
      erw [Labelled.forget_map, Labelled.comp_iso, Iso.trans_hom,
        labelledMap_map_iso, Functor.mapIso_hom, labelledComp_hom_app_iso,
        labelledId_hom_app_iso, Iso.app_hom]
      have h := A.modules.mapComp'_hom_app_comp_map_mapId'_hom_app (𝟙 _) rfl f.toLoc M.W
      rw [mapId'_eq_mapId] at h
      erw [Labelled.forget_map, Labelled.id_iso, Iso.refl_hom]
      erw [← compIso_hom _ _ _ _ (Category.id_comp f), modules_compIso_eq] at h
      exact h)
    (fun f M ↦ by
      apply (Labelled.forget (I := I) (G := G) (B := (A.obj (.mk _)).X)).map_injective
      erw [Labelled.forget_map, Labelled.comp_iso, Iso.trans_hom,
        labelledComp_hom_app_iso, labelledId_hom_app_iso, Iso.app_hom]
      have h := A.modules.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 _) rfl f.toLoc M.W
      rw [mapId'_eq_mapId] at h
      erw [Labelled.forget_map, Labelled.id_iso, Iso.refl_hom]
      erw [← compIso_hom _ _ _ _ (Category.comp_id f), modules_compIso_eq] at h
      exact h)

instance (X : LocallyDiscrete B) : IsGroupoid ((A.labelled I G).obj X) :=
  inferInstanceAs (IsGroupoid (Labelled I G (A.obj X).X))

@[simp] theorem labelled_obj (X : LocallyDiscrete B) :
    (A.labelled I G).obj X = Cat.of (Labelled I G (A.obj X).X) := by rfl

@[simp] theorem labelled_map_toFunctor (f : X ⟶ Y) :
    ((A.labelled I G).map f).toFunctor = A.labelledMap I G f := by rfl

variable {I G}

@[simp] theorem labelled_mapId_hom_app_iso (M : Labelled I G (A.obj X).X) :
    (((A.labelled I G).mapId X).hom.toNatTrans.app M).iso =
      (Cat.Hom.toNatIso (A.modules.mapId X)).app M.W :=
  A.labelledId_hom_app_iso M

@[simp] theorem labelled_mapComp_hom_app_iso (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Labelled I G (A.obj X).X) :
    (((A.labelled I G).mapComp f g).hom.toNatTrans.app M).iso =
      (Cat.Hom.toNatIso (A.modules.mapComp f g)).app M.W :=
  A.labelledComp_hom_app_iso f g (f ≫ g) rfl M

@[simp] theorem labelled_mapId_inv_app_iso (M : Labelled I G (A.obj X).X) :
    (((A.labelled I G).mapId X).inv.toNatTrans.app M).iso =
      ((Cat.Hom.toNatIso (A.modules.mapId X)).app M.W).symm :=
  A.labelledId_inv_app_iso M

@[simp] theorem labelled_mapComp_inv_app_iso (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Labelled I G (A.obj X).X) :
    (((A.labelled I G).mapComp f g).inv.toNatTrans.app M).iso =
      ((Cat.Hom.toNatIso (A.modules.mapComp f g)).app M.W).symm :=
  A.labelledComp_inv_app_iso f g (f ≫ g) rfl M

end CategoryTheory.Pseudofunctor.MonoidFamily
