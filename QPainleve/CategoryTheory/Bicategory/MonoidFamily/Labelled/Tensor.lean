/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.PointwiseProd
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Map
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Tensor.Action
public import TauCeti.CategoryTheory.Bicategory.Functor.Core

/-! # Tensoring labelled modules over a monoidal pseudofunctor -/

public noncomputable section

open CategoryTheory MonoidalCategory Mod.Labelled Functor.LaxMonoidal
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v w

namespace CategoryTheory.Pseudofunctor.MonoidFamily

open Limits Bicategory


variable {J : Type*} [Category* J] {F : LocallyDiscrete J ⥤ᵖ Cat.{u, max (u + 1) v w}}
    [∀ i, MonoidalCategory (F.obj i)] [∀ {i j} (a : i ⟶ j), (F.map a).toFunctor.Monoidal]
    [∀ i, HasImages (F.obj i)]
    (A : MonoidFamily F) (I : Type v) (G : Type w) (U : F.ObjectProperty)
    {i j k : LocallyDiscrete J}

local notation "D" => A.labelled I G
local notation "P" => Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory U)
local notation "S" => pointwiseProd (D) (P)
local notation "M" i:arg => Mod.Labelled I G (Mon.X (A.obj i))
local notation "L" i:arg =>
  Core (CategoryTheory.ObjectProperty.FullSubcategory (ObjectProperty.prop U i))

/-- Tensor labelled modules by objects of the chosen class in a single fibre. -/
def labelledTensor (i : LocallyDiscrete J) : M i × L i ⥤ M i :=
  let B : L i ⥤ M i ⥤ M i :=
    { obj Z := tensorBy Z.of.obj
      map g := (tensorByIso ((U.prop i).ι.mapIso g.iso)).hom
      map_id Z := NatTrans.ext (funext fun x ↦ by
        apply Mod.Labelled.hom_ext
        rw [tensorByIso_hom_app_iso]
        exact Iso.ext (x.W.tensorLeft.map_id Z.of.obj))
      map_comp g h := NatTrans.ext (funext fun x ↦ by
        apply Mod.Labelled.hom_ext
        rw [NatTrans.comp_app, comp_iso, tensorByIso_hom_app_iso,
          tensorByIso_hom_app_iso, tensorByIso_hom_app_iso]
        exact Iso.ext (x.W.tensorLeft.map_comp g.iso.hom.hom h.iso.hom.hom)) }
  Functor.uncurry.obj B.flip

local notation "T" i:arg => labelledTensor A I G U i

@[simp] theorem labelledTensor_obj (x : M i × L i) :
    (T i).obj x = (tensorBy (A := (A.obj i).X) x.2.of.obj).obj x.1 := by rfl

private theorem map_tensor {x y : M i × L i} (g : x ⟶ y) :
    ((T i).map g).iso.hom.hom = g.1.iso.hom.hom ⊗ₘ g.2.iso.hom.hom := by
  unfold labelledTensor
  erw [Functor.uncurry_obj_map, comp_iso, Iso.trans_hom, Mod.comp_hom', tensorBy_map_iso,
    tensorByIso_hom_app_iso, tensorHom_def]
  rfl

@[simp] theorem labelledTensor_map_iso_hom_hom {x y : M i × L i} (g : x ⟶ y) :
    ((T i).map g).iso.hom.hom =
      eqToHom (congrArg (fun m ↦ m.W.X) (A.labelledTensor_obj I G U x)) ≫
        (g.1.iso.hom.hom ⊗ₘ g.2.iso.hom.hom) ≫
        eqToHom (congrArg (fun m ↦ m.W.X) (A.labelledTensor_obj I G U y).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact A.map_tensor I G U g

theorem labelledTensor_eq_uncurry (i : LocallyDiscrete J)
    [∀ Z : F.obj i, (tensorRight Z).PreservesImageSubobjects] :
    letI := tensorAction (I := I) (G := G) (A := (A.obj i).X)
    T i = Functor.uncurry.obj ((U.prop i).ι.core ⋙
      MonoidalRightAction.curriedAction (Core (F.obj i)) (M i)).flip := by rfl

variable [F.IsMonoidal] [∀ i, Balanced (F.obj i)] [∀ i, HasEqualizers (F.obj i)]
    [∀ {i j} (a : i ⟶ j), (F.map a).toFunctor.PreservesEpimorphisms]
    [U.IsClosedUnderMapObj]
    [pres : ∀ i (Z : (U.prop i).FullSubcategory), (tensorRight Z.obj).PreservesImageSubobjects]

/-- The pullback tensorator on a labelled module and an object of the chosen class. -/
def labelledTensorIso (a : i ⟶ j) (x : M i × L i) :
    (T j).obj (((S).map a).toFunctor.obj x) ≅
      ((D).map a).toFunctor.obj ((T i).obj x) :=
  let := pres j ⟨_, U.map_obj x.2.of.property a⟩
  let : IsMonHom (N := (F.map a).toFunctor.obj (A.obj i).X) (A.map a).hom :=
    (A.map a).isMonHom_hom
  ((F.map a).toFunctor.mapLabelledRestrictTensorIso (A := (A.obj i).X) (B := (A.obj j).X)
    (I := I) (G := G) (A.map a).hom x.2.of.obj).app x.1

local notation "E" => labelledTensorIso A I G U

private theorem hom_tensor (a : i ⟶ j) (x : M i × L i) :
    ((E a x).hom).iso.hom.hom = μ (F.map a).toFunctor x.1.W.X x.2.of.obj := by
  let := pres j ⟨_, U.map_obj x.2.of.property a⟩
  let : IsMonHom (N := (F.map a).toFunctor.obj (A.obj i).X) (A.map a).hom :=
    (A.map a).isMonHom_hom
  exact (F.map a).toFunctor.mapLabelledRestrictTensorIso_hom_app_iso_hom_hom
    (A := (A.obj i).X) (B := (A.obj j).X) (A.map a).hom x.2.of.obj x.1

private theorem inv_tensor (a : i ⟶ j) (x : M i × L i) :
    ((E a x).inv).iso.hom.hom = Functor.OplaxMonoidal.δ (F.map a).toFunctor x.1.W.X x.2.of.obj := by
  let := pres j ⟨_, U.map_obj x.2.of.property a⟩
  let : IsMonHom (N := (F.map a).toFunctor.obj (A.obj i).X) (A.map a).hom :=
    (A.map a).isMonHom_hom
  exact (F.map a).toFunctor.mapLabelledRestrictTensorIso_inv_app_iso_hom_hom
    (A := (A.obj i).X) (B := (A.obj j).X) (A.map a).hom x.2.of.obj x.1

/-- The pullback comparison respects both module and tensor factor isomorphisms. -/
theorem labelledTensorIso_naturality (a : i ⟶ j) {x y : M i × L i} (g : x ⟶ y) :
    (T j).map (((S).map a).toFunctor.map g) ≫ (E a y).hom =
      (E a x).hom ≫ ((D).map a).toFunctor.map ((T i).map g) := by
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  let u := ((S).map a).toFunctor.map g
  let R := (F.map a).toFunctor
  change ((T j).map u).iso.hom.hom ≫ (E a y).hom.iso.hom.hom =
    (E a x).hom.iso.hom.hom ≫ R.map ((T i).map g).iso.hom.hom
  erw [hom_tensor, hom_tensor,
    map_tensor, map_tensor]
  exact μ_natural R g.1.iso.hom.hom g.2.iso.hom.hom

/-- Compatibility with reindexing along identities. -/
theorem labelledTensorIso_id (i : LocallyDiscrete J) (x : M i × L i) :
    (E (𝟙 i) x).hom ≫ ((D).mapId i).hom.toNatTrans.app ((T i).obj x) =
      (T i).map (((S).mapId i).hom.toNatTrans.app x) := by
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  erw [comp_iso, Iso.trans_hom, Mod.comp_hom', hom_tensor,
    map_tensor]
  change _ ≫ (((D).mapId i).hom.toNatTrans.app ((T i).obj x)).iso.hom.hom =
    (((D).mapId i).hom.toNatTrans.app x.1).iso.hom.hom ⊗ₘ
      (((P).mapId i).hom.toNatTrans.app x.2).iso.hom.hom
  erw [labelled_mapId_hom_app_iso, labelled_mapId_hom_app_iso, Iso.app_hom,
    Iso.app_hom, Cat.Hom.toNatIso_hom, modules_mapId_hom_app_hom, modules_mapId_hom_app_hom,
    core_mapId_hom_app_iso_hom]
  have h := (F.isMonoidal_mapId_hom i).tensor x.1.W.X x.2.of.obj
  rw [id_μ, Category.comp_id] at h
  exact h

/-- Compatibility with reindexing along a composite. -/
theorem labelledTensorIso_comp (a : i ⟶ j) (b : j ⟶ k) (x : M i × L i) :
    (E (a ≫ b) x).hom ≫ ((D).mapComp a b).hom.toNatTrans.app ((T i).obj x) =
      (T k).map (((S).mapComp a b).hom.toNatTrans.app x) ≫
        (E b (((S).map a).toFunctor.obj x)).hom ≫ ((D).map b).toFunctor.map (E a x).hom := by
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  change (E (a ≫ b) x).hom.iso.hom.hom ≫
    (((D).mapComp a b).hom.toNatTrans.app ((T i).obj x)).iso.hom.hom =
    ((T k).map (((S).mapComp a b).hom.toNatTrans.app x)).iso.hom.hom ≫
      (E b (((S).map a).toFunctor.obj x)).hom.iso.hom.hom ≫
        (F.map b).toFunctor.map (E a x).hom.iso.hom.hom
  erw [hom_tensor, map_tensor]
  change _ ≫ (((D).mapComp a b).hom.toNatTrans.app ((T i).obj x)).iso.hom.hom =
    ((((D).mapComp a b).hom.toNatTrans.app x.1).iso.hom.hom ⊗ₘ
      (((P).mapComp a b).hom.toNatTrans.app x.2).iso.hom.hom) ≫
      (E b (((S).map a).toFunctor.obj x)).hom.iso.hom.hom ≫
        (F.map b).toFunctor.map (E a x).hom.iso.hom.hom
  erw [labelled_mapComp_hom_app_iso, labelled_mapComp_hom_app_iso, Iso.app_hom,
    Iso.app_hom, Cat.Hom.toNatIso_hom, modules_mapComp_hom_app_hom, modules_mapComp_hom_app_hom,
    core_mapComp_hom_app_iso_hom, hom_tensor,
    hom_tensor]
  exact (F.isMonoidal_mapComp_hom a b).tensor x.1.W.X x.2.of.obj

/-- The tensor action by a pullback-stable class of objects. -/
def labelledTensorAction : S ⟶ D :=
  .ofComponents (fun i ↦ T i)
    (fun a ↦ NatIso.ofComponents (E a) (fun g ↦ A.labelledTensorIso_naturality I G U a g))
    (A.labelledTensorIso_id I G U) (fun a b ↦ A.labelledTensorIso_comp I G U a b)

local notation "α" => labelledTensorAction A I G U

@[simp] theorem labelledTensorAction_app_toFunctor (i : LocallyDiscrete J) :
    ((α).app i).toFunctor = T i := by rfl


theorem labelledTensorAction_app_obj (x : M i × L i) :
    ((α).app i).toFunctor.obj x = (T i).obj x := by rfl

@[simp] theorem labelledTensorAction_naturality_hom_app (a : i ⟶ j) (x : M i × L i) :
    ((α).naturality a).hom.toNatTrans.app x =
      eqToHom (A.labelledTensorAction_app_obj I G U (((S).map a).toFunctor.obj x)) ≫
        (E a x).hom ≫
        eqToHom (congrArg ((D).map a).toFunctor.obj
          (A.labelledTensorAction_app_obj I G U x).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem labelledTensorAction_naturality_inv_app (a : i ⟶ j) (x : M i × L i) :
    ((α).naturality a).inv.toNatTrans.app x =
      eqToHom (congrArg ((D).map a).toFunctor.obj
          (A.labelledTensorAction_app_obj I G U x)) ≫
        (E a x).inv ≫
        eqToHom (A.labelledTensorAction_app_obj I G U (((S).map a).toFunctor.obj x)).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

theorem labelledTensorAction_obj (x : M i × L i) :
    ((α).app i).toFunctor.obj x = (tensorBy (A := (A.obj i).X) x.2.of.obj).obj x.1 := by rfl

@[simp] theorem labelledTensorIso_hom_iso_hom_hom
    (a : i ⟶ j) (x : M i × L i) :
    ((E a x).hom).iso.hom.hom =
      eqToHom (congrArg (fun m ↦ m.W.X)
        (A.labelledTensor_obj I G U (((S).map a).toFunctor.obj x))) ≫
        μ (F.map a).toFunctor x.1.W.X x.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ (F.map a).toFunctor.obj m.W.X)
          (A.labelledTensor_obj I G U x).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact A.hom_tensor I G U a x

@[simp] theorem labelledTensorIso_inv_iso_hom_hom
    (a : i ⟶ j) (x : M i × L i) :
    ((E a x).inv).iso.hom.hom =
      eqToHom (congrArg (fun m ↦ (F.map a).toFunctor.obj m.W.X)
          (A.labelledTensor_obj I G U x)) ≫
        Functor.OplaxMonoidal.δ (F.map a).toFunctor x.1.W.X x.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ m.W.X)
        (A.labelledTensor_obj I G U (((S).map a).toFunctor.obj x)).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact A.inv_tensor I G U a x

theorem labelledTensorAction_naturality_hom_app_iso_hom_hom
    (a : i ⟶ j) (x : M i × L i) :
    (((α).naturality a).hom.toNatTrans.app x).iso.hom.hom =
      eqToHom (congrArg (fun m ↦ m.W.X)
        (A.labelledTensorAction_obj I G U (((S).map a).toFunctor.obj x))) ≫
        μ (F.map a).toFunctor x.1.W.X x.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ (F.map a).toFunctor.obj m.W.X)
          (A.labelledTensorAction_obj I G U x).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact A.hom_tensor I G U a x

theorem labelledTensorAction_naturality_inv_app_iso_hom_hom
    (a : i ⟶ j) (x : M i × L i) :
    (((α).naturality a).inv.toNatTrans.app x).iso.hom.hom =
      eqToHom (congrArg (fun m ↦ (F.map a).toFunctor.obj m.W.X)
          (A.labelledTensorAction_obj I G U x)) ≫
        Functor.OplaxMonoidal.δ (F.map a).toFunctor x.1.W.X x.2.of.obj ≫
        eqToHom (congrArg (fun m ↦ m.W.X)
        (A.labelledTensorAction_obj I G U (((S).map a).toFunctor.obj x)).symm) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact A.inv_tensor I G U a x

end CategoryTheory.Pseudofunctor.MonoidFamily
