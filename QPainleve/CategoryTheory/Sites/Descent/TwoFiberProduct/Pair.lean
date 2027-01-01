/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-! # Pairing compatible descent data and morphisms in a 2-fibre product -/

public section

open CategoryTheory Bicategory Limits CategoricalPullback Opposite
open scoped Pseudofunctor.StrongTrans

universe t u' v' v u

namespace TauCeti.Stack.twoFiberProduct

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C]
    {F G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', max u' v'}} (α : F ⟶ H) (β : G ⟶ H)
    {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

local notation "D" => CategoricalPullback (α.mapDescentData f) (β.mapDescentData f)

section

variable {U V Y : C} {x : Fiber α β (op U)} {y : Fiber α β (op V)}
    (u : Y ⟶ U) (v : Y ⟶ V)
    (a : (F.map u.op.toLoc).toFunctor.obj x.fst ⟶ (F.map v.op.toLoc).toFunctor.obj y.fst)
    (b : (G.map u.op.toLoc).toFunctor.obj x.snd ⟶ (G.map v.op.toLoc).toFunctor.obj y.snd)
    (h : α.mapPullHom a ≫ (H.map v.op.toLoc).toFunctor.map y.iso.hom =
      (H.map u.op.toLoc).toFunctor.map x.iso.hom ≫ β.mapPullHom b)

/-- A square between pullbacks of the structure isomorphisms gives a
morphism of the two pullbacks in the 2-fibre product. -/
def homOfMapPullHom :
    (map α β u.op).obj x ⟶ (map α β v.op).obj y where
  fst := a
  snd := b
  w := by
    change (α.app _).toFunctor.map a ≫ (mapIso α β v.op y).hom =
      (mapIso α β u.op x).hom ≫ (β.app _).toFunctor.map b
    rw [mapIso_hom, mapIso_hom]
    have hw := congrArg (fun z ↦ (α.naturality u.op.toLoc).hom.toNatTrans.app x.fst ≫
      z ≫ (β.naturality v.op.toLoc).inv.toNatTrans.app y.snd) h
    simp only [StrongTrans.mapPullHom_def, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app_assoc, Cat.Hom.hom_inv_id_toNatTrans_app] at hw
    simp only [Category.assoc]
    erw [Category.comp_id] at hw
    exact hw

@[simp] theorem homOfMapPullHom_fst :
    (homOfMapPullHom α β u v a b h).fst = a := by rfl

@[simp] theorem homOfMapPullHom_snd :
    (homOfMapPullHom α β u v a b h).snd = b := by rfl

end

/-- Pair two descent data with a specified isomorphism of their images. -/
def descentDataMk (d : D) : (twoFiberProduct α β).DescentData f where
  obj i := ⟨d.fst.obj i, d.snd.obj i, DescentData.isoApp d.iso i⟩
  hom Y q i j u v hu hv :=
    homOfMapPullHom α β (x := ⟨_, _, DescentData.isoApp d.iso i⟩)
      (y := ⟨_, _, DescentData.isoApp d.iso j⟩) u v
      (d.fst.hom q u v hu hv) (d.snd.hom q u v hu hv) (by
        simp only [DescentData.isoApp_hom]
        exact (d.iso.hom.comm q u v hu hv).symm)
  pullHom_hom _ _ g q q' hq _ _ u v hu hv gu gv hgu hgv := by
    apply CategoricalPullback.hom_ext
    · erw [pullHom_fst]
      exact d.fst.pullHom_hom g q q' hq u v hu hv gu gv hgu hgv
    · erw [pullHom_snd]
      exact d.snd.pullHom_hom g q q' hq u v hu hv gu gv hgu hgv
  hom_self _ q _ g hg := CategoricalPullback.hom_ext (d.fst.hom_self q g hg) (d.snd.hom_self q g hg)
  hom_comp _ q _ _ _ a b c ha hb hc :=
    CategoricalPullback.hom_ext (d.fst.hom_comp q a b c ha hb hc) (d.snd.hom_comp q a b c ha hb hc)

@[simp] theorem descentDataFst_obj_descentDataMk (d : D) :
    (descentDataFst α β f).obj (descentDataMk α β f d) = d.fst := by rfl

@[simp] theorem descentDataSnd_obj_descentDataMk (d : D) :
    (descentDataSnd α β f).obj (descentDataMk α β f d) = d.snd := by rfl

@[simp] theorem descentDataMk_obj (d : D) (i : ι) :
    (descentDataMk α β f d).obj i =
      ⟨d.fst.obj i, d.snd.obj i, DescentData.isoApp d.iso i⟩ := by rfl

variable {α β} {f}

/-- Pair compatible morphisms between the descent data of two global objects. -/
def descentDataHomMk {M N : (twoFiberProduct α β).obj (.mk (op S))}
    (a : (F.toDescentData f).obj M.fst ⟶ (F.toDescentData f).obj N.fst)
    (b : (G.toDescentData f).obj M.snd ⟶ (G.toDescentData f).obj N.snd)
    (h : ∀ i, α.mapPullHom (a.hom i) ≫ (H.map (f i).op.toLoc).toFunctor.map N.iso.hom =
       (H.map (f i).op.toLoc).toFunctor.map M.iso.hom ≫ β.mapPullHom (b.hom i)) :
    ((twoFiberProduct α β).toDescentData f).obj M ⟶
      ((twoFiberProduct α β).toDescentData f).obj N where
  hom i := homOfMapPullHom α β (x := M) (y := N) (f i) (f i) (a.hom i) (b.hom i) (h i)
  comm Y q i j u v hu hv := by
    apply CategoricalPullback.hom_ext
    · erw [comp_fst', toDescentData_obj_hom_fst, comp_fst', toDescentData_obj_hom_fst]
      exact a.comm q u v hu hv
    · erw [comp_snd', toDescentData_obj_hom_snd, comp_snd', toDescentData_obj_hom_snd]
      exact b.comm q u v hu hv

@[simp] theorem homFst_descentDataHomMk {M N : (twoFiberProduct α β).obj (.mk (op S))}
    (a : (F.toDescentData f).obj M.fst ⟶ (F.toDescentData f).obj N.fst)
    (b : (G.toDescentData f).obj M.snd ⟶ (G.toDescentData f).obj N.snd)
    (h : ∀ i, α.mapPullHom (a.hom i) ≫ (H.map (f i).op.toLoc).toFunctor.map N.iso.hom =
       (H.map (f i).op.toLoc).toFunctor.map M.iso.hom ≫ β.mapPullHom (b.hom i)) :
    homFst α β f (descentDataHomMk a b h) = a := by
  exact DescentData.hom_ext fun _ ↦ rfl

@[simp] theorem homSnd_descentDataHomMk {M N : (twoFiberProduct α β).obj (.mk (op S))}
    (a : (F.toDescentData f).obj M.fst ⟶ (F.toDescentData f).obj N.fst)
    (b : (G.toDescentData f).obj M.snd ⟶ (G.toDescentData f).obj N.snd)
    (h : ∀ i, α.mapPullHom (a.hom i) ≫ (H.map (f i).op.toLoc).toFunctor.map N.iso.hom =
       (H.map (f i).op.toLoc).toFunctor.map M.iso.hom ≫ β.mapPullHom (b.hom i)) :
    homSnd α β f (descentDataHomMk a b h) = b := by
  exact DescentData.hom_ext fun _ ↦ rfl

end TauCeti.Stack.twoFiberProduct
