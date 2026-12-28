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
    [∀ X, HasImages (F.obj X)]
    (A : MonoidFamily F) (I G : Type*) {X Y Z : LocallyDiscrete B}

private theorem map_hom (f : X ⟶ Y) {M N : Labelled I G (A.obj X).X} (g : M ⟶ N) :
    ((A.labelledMap I G f).map g).iso.hom.hom =
      (F.map f).toFunctor.map g.iso.hom.hom := by rfl

variable [F.HasMonoidalComparisons]

private theorem id_hom (M : Labelled I G (A.obj X).X) :
    ((A.labelledId I G X).hom.app M).iso.hom.hom =
      (F.mapId X).hom.toNatTrans.app M.W.X := by
  rw [labelledId_hom_app_iso]
  exact A.reindexId_hom_app_hom M.W

variable [∀ X, Balanced (F.obj X)] [∀ X, HasEqualizers (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.PreservesEpimorphisms]

private theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (w : f ≫ g = k)
    (M : Labelled I G (A.obj X).X) :
    ((A.labelledComp I G f g k w).hom.app M).iso.hom.hom =
      (F.mapComp' f g k w).hom.toNatTrans.app M.W.X := by
  rw [labelledComp_hom_app_iso]
  exact A.reindexComp_hom_app_hom f g k w M.W

/-- Modules with an indexed family of subobjects and isomorphisms carrying
each subobject to the corresponding one, contravariant for diagrams on an opposite. -/
@[expose] def labelled :=
  LocallyDiscrete.mkCatPseudofunctor (B₀ := B)
    (obj := fun X ↦ Cat.of (Labelled I G (A.obj (.mk X)).X))
    (fun f ↦ A.labelledMap I G f.toLoc) (fun X ↦ A.labelledId I G (.mk X))
    (fun f g k w ↦ A.labelledComp I G f.toLoc g.toLoc k.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, w]))
    (fun f g h fg gh fgh hfg hgh hfgh M ↦ by
      apply Labelled.hom_ext
      apply Iso.ext
      apply Mod.hom_ext
      erw [Labelled.comp_iso, Labelled.comp_iso, Iso.trans_hom, Iso.trans_hom,
        Mod.comp_hom, Mod.comp_hom, map_hom, comp_hom, comp_hom, comp_hom, comp_hom]
      exact F.compIso_hom_comp_map_compIso_hom f g h fg gh fgh hfg hgh hfgh M.W.X)
    (fun f M ↦ by
      apply Labelled.hom_ext
      apply Iso.ext
      apply Mod.hom_ext
      erw [Labelled.comp_iso, Iso.trans_hom, Mod.comp_hom, map_hom, comp_hom, id_hom]
      have h := F.mapComp'_hom_app_comp_map_mapId'_hom_app (𝟙 _) rfl f.toLoc M.W.X
      rw [mapId'_eq_mapId] at h
      exact h)
    (fun f M ↦ by
      apply Labelled.hom_ext
      apply Iso.ext
      apply Mod.hom_ext
      erw [Labelled.comp_iso, Iso.trans_hom, Mod.comp_hom, comp_hom, id_hom]
      have h := F.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 _) rfl f.toLoc M.W.X
      rw [mapId'_eq_mapId] at h
      exact h)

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
