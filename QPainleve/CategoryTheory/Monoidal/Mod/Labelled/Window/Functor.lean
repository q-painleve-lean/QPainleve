/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Basic
import QPainleve.CategoryTheory.Subobject.MapIso

/-! # Evaluation of a labelled module at one window -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe v

namespace CategoryTheory.Mod.Labelled

variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
    [WellPowered.{v} C] [Limits.HasWidePullbacks.{v} C]
    {I G : Type*} {A : C} [MonObj A]

variable {V W : Mod.Labelled I G A} (t : I → G)

local notation "F" => Mod.Labelled I G A

/-- An isomorphism of labelled modules restricts to their intersections. -/
def windowIso (a : V ⟶ W) : (window V t : C) ≅ (window W t : C) :=
  Subobject.mapIsoToOrderIsoObjIso ((Mod.forget A).mapIso a.iso) (window V t) ≪≫
    Subobject.isoOfEq _ _ (map_window a t)

@[reassoc (attr := simp)]
theorem windowIso_hom_arrow (a : V ⟶ W) :
    (windowIso t a).hom ≫ (window W t).arrow = (window V t).arrow ≫ a.iso.hom.hom := by
  erw [windowIso, Iso.trans_hom, Category.assoc, Subobject.isoOfEq, Subobject.ofLE_arrow,
    Subobject.mapIsoToOrderIsoObjIso_hom_arrow]
  rfl

@[reassoc (attr := simp)]
theorem windowIso_inv_arrow (a : V ⟶ W) :
    (windowIso t a).inv ≫ (window V t).arrow = (window W t).arrow ≫ a.iso.inv.hom := by
  rw [Iso.inv_comp_eq, windowIso_hom_arrow_assoc]
  exact ((Category.comp_id _).symm.trans (congrArg ((window V t).arrow ≫ ·)
    ((Mod.forget A).mapIso a.iso).hom_inv_id.symm))

@[simp] theorem windowIso_id (V : F) : (windowIso t (𝟙 V)).hom = 𝟙 _ := by
  apply (cancel_mono (window V t).arrow).mp
  rw [windowIso_hom_arrow, Category.id_comp]
  exact Category.comp_id _

@[reassoc, simp]
theorem windowIso_comp {Z : F} (a : V ⟶ W) (b : W ⟶ Z) :
    (windowIso t (a ≫ b)).hom = (windowIso t a).hom ≫ (windowIso t b).hom := by
  apply (cancel_mono (window Z t).arrow).mp
  rw [windowIso_hom_arrow, Category.assoc, windowIso_hom_arrow, windowIso_hom_arrow_assoc]
  rfl

/-- The window as a functor on the groupoid of labelled modules. -/
def windowFunctor : F ⥤ C where
  obj V := window V t
  map a := (windowIso t a).hom
  map_id V := windowIso_id t V
  map_comp a b := windowIso_comp t a b

@[simp] theorem windowFunctor_obj (X : F) :
    (windowFunctor t).obj X = (window X t : C) := by rfl

@[simp] theorem windowFunctor_map (a : V ⟶ W) :
    (windowFunctor t).map a = eqToHom (windowFunctor_obj t V) ≫
      (windowIso t a).hom ≫ eqToHom (windowFunctor_obj t W).symm := by
  simp only [windowFunctor]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The natural inclusion in the underlying object. -/
def windowInclusion : windowFunctor t ⟶ (Mod.Labelled.forget ⋙ Mod.forget A) where
  app X := eqToHom (windowFunctor_obj t X) ≫ (window X t).arrow
  naturality V W a := by
    simp only [windowFunctor]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    exact windowIso_hom_arrow t a

@[simp] theorem windowInclusion_app (X : F) :
    (windowInclusion t).app X = eqToHom (windowFunctor_obj t X) ≫ (window X t).arrow := by rfl

end CategoryTheory.Mod.Labelled

namespace CategoryTheory.Mod.Labelled.Restricted

variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
    [WellPowered.{v} C] [Limits.HasWidePullbacks.{v} C]
    {I G : Type*} {A : C} [MonObj A]
    {P : ObjectProperty (Mod.Labelled I G A)} {V W : P.FullSubcategory} (t : I → G)

/-- Restrict window evaluation to a full subgroupoid of labelled modules. -/
def windowFunctor : P.FullSubcategory ⥤ C := P.ι ⋙ Mod.Labelled.windowFunctor t

@[simp] theorem windowFunctor_obj (X : P.FullSubcategory) :
    (windowFunctor t).obj X = (window X t : C) :=
  Mod.Labelled.windowFunctor_obj t X.obj

@[simp] theorem windowFunctor_map (a : V ⟶ W) :
    (windowFunctor t).map a = eqToHom (windowFunctor_obj t V) ≫
      (Mod.Labelled.windowIso t a.hom).hom ≫ eqToHom (windowFunctor_obj t W).symm :=
  Mod.Labelled.windowFunctor_map t a.hom

/-- Include the selected window into the underlying object. -/
def inclusion (V : P.FullSubcategory) : (windowFunctor t).obj V ⟶ V.obj.W.X :=
  (Mod.Labelled.windowInclusion t).app V.obj

@[simp] theorem inclusion_eq (V : P.FullSubcategory) :
    inclusion t V = eqToHom (windowFunctor_obj t V) ≫ (window V t).arrow := by rfl

instance mono_inclusion (V : P.FullSubcategory) : Mono (inclusion t V) := by
  rw [inclusion_eq]
  infer_instance

@[reassoc] theorem map_inclusion (a : V ⟶ W) :
    (windowFunctor t).map a ≫ inclusion t W = inclusion t V ≫ a.hom.iso.hom.hom := by
  exact (Mod.Labelled.windowInclusion t).naturality a.hom

end CategoryTheory.Mod.Labelled.Restricted
