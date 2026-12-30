/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single.Diagram
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.InverseComponents
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Single sheaves as a family of derived objects

A class of sheaves stable under ordinary pullback embeds in the derived
groupoids in a fixed degree provided its objects are acyclic for the
pullbacks in the diagram. Only the comparison on the chosen objects
needs to be invertible.
-/

public noncomputable section

open CategoryTheory DerivedCategory
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable [∀ X : Scheme.{u}, HasDerivedCategory.{u} X.Modules]
    {J : Type*} [Category* J] {S : J ⥤ Scheme.{u}}
    (P : (overDiagram S).core.ObjectProperty) [P.IsClosedUnderMapObj]
    (n : ℤ)
    (h : ∀ {i j : LocallyDiscrete Jᵒᵖ} (a : i ⟶ j) (M : P.Obj i),
      IsIso (((S.map a.as.unop).derivedPullbackSingleHom n).app M.obj.of))

variable {i j : LocallyDiscrete Jᵒᵖ}

/-- The pullback comparison on a full groupoid of acyclic sheaves. -/
def singleFamilyIso (a : i ⟶ j) :
    ((P.prop i).ι ⋙ (singleFunctor (S.obj i.as.unop).Modules n).core) ⋙
        ((derivedOverDiagram S).core.map a).toFunctor ≅
      P.map a ⋙ ((P.prop j).ι ⋙ (singleFunctor (S.obj j.as.unop).Modules n).core) :=
  NatIso.ofComponents (fun M ↦ Core.isoMk (@asIso _ _ _ _ _ (h a M)))
    (fun f ↦ Core.hom_ext
      (((S.map a.as.unop).derivedPullbackSingleHom n).naturality f.hom.iso.hom))

@[simp] theorem singleFamilyIso_hom_app_iso_hom (a : i ⟶ j) (M : P.Obj i) :
    ((singleFamilyIso P n h a).hom.app M).iso.hom =
      ((S.map a.as.unop).derivedPullbackSingleHom n).app M.obj.of := by rfl

@[simp] theorem singleFamilyIso_inv_app_iso_hom (a : i ⟶ j) (M : P.Obj i) :
    ((singleFamilyIso P n h a).inv.app M).iso.hom = @inv _ _ _ _ _ (h a M) := by rfl

/-- Place acyclic sheaves in degree `n`, compatibly with all transition maps. -/
def singleFamily : P.fullsubcategory ⟶ (derivedOverDiagram S).core :=
  Pseudofunctor.StrongTrans.ofInverseComponents
    (F := P.fullsubcategory) (G := (derivedOverDiagram S).core)
    (fun i ↦ (P.prop i).ι ⋙ (singleFunctor (S.obj i.as.unop).Modules n).core)
    (fun a ↦ singleFamilyIso P n h a)
    (fun i M ↦ by
      apply Core.hom_ext
      erw [coreCategory_comp_iso, Iso.trans_hom, singleFamilyIso_hom_app_iso_hom,
        Functor.core_map_iso_hom, (overDiagram S).core_mapId_hom_app_iso_hom,
        (derivedOverDiagram S).core_mapId_hom_app_iso_hom]
      exact derivedPullbackSingleHom_mapId S i n M.obj.of)
    (fun a b M ↦ by
      apply Core.hom_ext
      erw [coreCategory_comp_iso, Iso.trans_hom, singleFamilyIso_hom_app_iso_hom,
        Functor.core_map_iso_hom, (overDiagram S).core_mapComp_hom_app_iso_hom]
      conv_rhs =>
        erw [coreCategory_comp_iso, Iso.trans_hom,
          (derivedOverDiagram S).core_mapComp_hom_app_iso_hom, coreCategory_comp_iso, Iso.trans_hom]
      exact derivedPullbackSingleHom_mapComp S a b n M.obj.of)

@[simp] theorem singleFamily_app_toFunctor (i : LocallyDiscrete Jᵒᵖ) :
    ((singleFamily P n h).app i).toFunctor =
      (P.prop i).ι ⋙ (singleFunctor (S.obj i.as.unop).Modules n).core := by rfl

@[simp] theorem singleFamily_naturality_inv_app_iso_hom (a : i ⟶ j) (M : P.Obj i) :
    (((singleFamily P n h).naturality a).inv.toNatTrans.app M).iso.hom =
      eqToHom (by rw [Cat.Hom.comp_toFunctor, singleFamily_app_toFunctor]; rfl) ≫
        ((S.map a.as.unop).derivedPullbackSingleHom n).app M.obj.of ≫
          eqToHom (by rw [Cat.Hom.comp_toFunctor, singleFamily_app_toFunctor]; rfl) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact singleFamilyIso_hom_app_iso_hom P n h a M

@[simp] theorem singleFamily_naturality_hom_app_iso_hom (a : i ⟶ j) (M : P.Obj i) :
    (((singleFamily P n h).naturality a).hom.toNatTrans.app M).iso.hom =
      eqToHom (by rw [Cat.Hom.comp_toFunctor, singleFamily_app_toFunctor]; rfl) ≫
        @inv _ _ _ _ _ (h a M) ≫
          eqToHom (by rw [Cat.Hom.comp_toFunctor, singleFamily_app_toFunctor]; rfl) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact singleFamilyIso_inv_app_iso_hom P n h a M

instance singleFamily_full (i : LocallyDiscrete Jᵒᵖ) :
    ((singleFamily P n h).app i).toFunctor.Full := by
  rw [singleFamily_app_toFunctor]
  let Q : ObjectProperty (Core (S.obj i.as.unop).Modules) := P.prop i
  exact Functor.Full.comp Q.ι (singleFunctor (S.obj i.as.unop).Modules n).core

instance singleFamily_faithful (i : LocallyDiscrete Jᵒᵖ) :
    ((singleFamily P n h).app i).toFunctor.Faithful := by
  rw [singleFamily_app_toFunctor]
  let Q : ObjectProperty (Core (S.obj i.as.unop).Modules) := P.prop i
  exact Functor.Faithful.comp Q.ι (singleFunctor (S.obj i.as.unop).Modules n).core

end AlgebraicGeometry.Scheme.Modules
